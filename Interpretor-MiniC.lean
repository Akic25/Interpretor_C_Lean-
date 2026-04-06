inductive AExp: Type where
|num : Int->AExp
|var : String -> AExp
|add : AExp -> AExp -> AExp
|min : AExp -> AExp -> AExp
|mul : AExp -> AExp -> AExp
|div : AExp -> AExp -> AExp
|mod : AExp -> AExp -> AExp
|addr :String -> AExp -- &x adresa
|deref : AExp -> AExp -- *x
|call :String -> List AExp -> AExp
deriving Repr

open AExp

instance : Coe String AExp where
  coe s := AExp.var s
instance : OfNat AExp n where
  ofNat := num n

infixl:65 " +' " => add
infixl:65 " -' " => min
infixl:70 " *' " => mul
infixl:70 " /' " => div
infixl:70 " %' " => mod

inductive BExp: Type where
| t : BExp
| f : BExp
|eg : AExp -> AExp -> BExp --=
|lte : AExp -> AExp -> BExp -- <
|lteg : AExp -> AExp -> BExp --<=
|gte : AExp -> AExp -> BExp   -- >=
|gt : AExp -> AExp -> BExp   -- >
|neg : BExp ->BExp --neg
|and : BExp -> BExp -> BExp
|or : BExp -> BExp -> BExp
deriving Repr

open BExp
infix:60 "<'" => lte
infix:60 "<='" => lteg
infix:60 ">'" => gt
infix:60 ">='" => gte
infix:60 "=='" => eg
prefix:75 "!'" => neg

infix:50 "&&'" => and
infix:45 "||'" => or

inductive Stmt:Type where
| skip : Stmt
| print : AExp -> Stmt
| assign : String -> AExp -> Stmt  -- x = a
| seq : Stmt -> Stmt -> Stmt  -- s1; s2
| if: BExp -> Stmt -> Stmt -> Stmt -- if
| while : BExp -> Stmt -> Stmt  -- while
| do_while :Stmt -> BExp -> Stmt
| for :Stmt ->BExp -> Stmt -> Stmt -> Stmt
| incr : String -> Stmt -- x++
| decr : String -> Stmt -- x--
| add_assign : String -> AExp -> Stmt -- x+=1
| min_assign : String -> AExp -> Stmt -- x-=1
| assert: BExp -> Stmt
| return_s : AExp -> Stmt -- return x
| void_call : String -> List AExp -> Stmt  -- f();
| store : AExp -> AExp -> Stmt  -- *dest = val
deriving Repr

open Stmt
infix:10 " ;;" => Stmt.seq
infix:20 " *=' " => Stmt.store

set_option pp.notation false

#check 2 <=' 3 &&' 5 <=' 7
#check !' ("i" <=' "n" +' 1)
#check 2 ==' 5 ||' (4 -' 5) <=' 10

abbrev Address := Int
abbrev Name := String

structure Func where
  nume : Name
  params : List Name
  body : Stmt

structure State where
  env : String -> Int
  mem : Int -> Int
  next : Int
  lista_f : List Func
  ret : Option Int
  output : List Int

def State.gol : State := {
  env := fun _ => 0,
  mem := fun _ => 0,
  next  := 1, -- pornim de la 1
  lista_f := [],
  ret := none
  output := []
}

def update_adresa (s : State) (addr : Int) (val : Int) : State :=
  { s with mem := fun a => if a == addr then val else s.mem a }

def find_func (name : String) (funcs : List Func) : Option Func :=
  funcs.find? (fun f => f.nume == name) -- gaseste dupa nume

def alloc (s : State) (name : String) : State := --alocam variabila noua
  { s with
    env := fun n => if n == name then s.next  else s.env n,
    next  := s.next + 1
  }

def update (σ : State) (x : String) (v : Int) : State :=
  let addr := σ.env x
  if addr == 0 then
    let σ' := { σ with env := (fun n => if n == x then σ.next else σ.env n), next := σ.next + 1 }
    {
      σ' with mem := (fun a => if a == σ.next then v else σ'.mem a)
    }
  else
    {
       σ with mem := (fun a => if a == addr then v else σ.mem a)
    }

mutual
partial def interp_aexp (e : AExp) (σ : State) (gas : Nat := 1000) : Int :=
  match gas with
    | 0 => 0
    | gas' + 1 =>
      match e with
  | num n => n
  | var x => σ.mem (σ.env x)
  | AExp.add a1 a2 => (interp_aexp a1 σ gas') + (interp_aexp a2 σ gas')
  | AExp.min a1 a2 => (interp_aexp a1 σ gas') - (interp_aexp a2 σ gas')
  | AExp.mul a1 a2 => (interp_aexp a1 σ gas') * (interp_aexp a2 σ gas')
  | AExp.div a1 a2 => (interp_aexp a1 σ gas') / (interp_aexp a2 σ gas')
  | AExp.mod a1 a2 => (interp_aexp a1 σ gas') % (interp_aexp a2 σ gas')
  | addr x => σ.env x
  | deref a => σ.mem (interp_aexp a σ gas')
  | call nume_f args =>
          match find_func nume_f σ.lista_f with
          | none => 0
          | some fn =>
              let valori_args := args.map (fun a => interp_aexp a σ gas')
              let stare_locala := { σ with env := (fun _ => 0), ret := none }
              let perechi := List.zip fn.params valori_args

              let stare_gata := perechi.foldl (fun stare_curenta pereche =>
                  let nume := pereche.fst
                  let valoare := pereche.snd
                  update stare_curenta nume valoare
              ) stare_locala

              match interp_stmt fn.body stare_gata gas' with
              | none => 0
              | some stare_finala =>
                  match stare_finala.ret with
                  | some val => val
                  | none => 0


partial def interp_bexp (e : BExp) (σ : State) (gas : Nat := 1000) : Bool :=
    match gas with
    | 0 => false
    | gas' + 1 =>
      match e with
      | BExp.t => true
      | BExp.f => false
      | BExp.eg a1 a2 => (interp_aexp a1 σ gas') == (interp_aexp a2 σ gas')
      | BExp.lte a1 a2 => (interp_aexp a1 σ gas') < (interp_aexp a2 σ gas')
      | BExp.lteg a1 a2 => (interp_aexp a1 σ gas') <= (interp_aexp a2 σ gas')
      | BExp.gt a1 a2 => (interp_aexp a1 σ gas') > (interp_aexp a2 σ gas')
      | BExp.gte a1 a2 => (interp_aexp a1 σ gas') >= (interp_aexp a2 σ gas')
      | BExp.neg b => !(interp_bexp b σ gas')
      | BExp.and b1 b2 => (interp_bexp b1 σ gas') && (interp_bexp b2 σ gas')
      | BExp.or b1 b2 => (interp_bexp b1 σ gas') || (interp_bexp b2 σ gas')

partial def interp_stmt (s : Stmt) (σ : State) (gas : Nat := 1000) : Option State :=
  match gas with
  | 0 => none
  | gas' + 1 =>
    match s with
    | Stmt.skip => some σ
    | Stmt.print a =>
      let val := interp_aexp a σ gas'
      some { σ with output := σ.output ++ [val] }
    | Stmt.assign x a =>
        let val := interp_aexp a σ
        some (update σ x val)
    | Stmt.seq s1 s2 =>
        match interp_stmt s1 σ gas' with
        | none => none
        | some σ' => interp_stmt s2 σ' gas'
    | Stmt.if b s1 s2 =>
        if interp_bexp b σ then
          interp_stmt s1 σ gas'
        else
          interp_stmt s2 σ gas'
    | Stmt.while b body =>
        if interp_bexp b σ then
          match interp_stmt body σ gas' with
          | none => none
          | some σ' => interp_stmt (Stmt.while b body) σ' gas'
        else
          some σ
    | Stmt.do_while body b =>
         match interp_stmt body σ gas' with
         | none => none
         | some σ' =>
            if interp_bexp b σ' then
               interp_stmt (Stmt.do_while body b) σ' gas'
            else
               some σ'
    | Stmt.for init cond step body =>
         match interp_stmt init σ gas' with
         | none => none
         | some σ_init =>
             let loop := Stmt.while cond (Stmt.seq body step)
             interp_stmt loop σ_init gas'
    | incr x => some (update σ x ((σ.mem (σ.env x)) + 1))
    | decr x => some (update σ x ((σ.mem (σ.env x)) - 1))
    | add_assign x a => some (update σ x ((σ.mem (σ.env x)) + (interp_aexp a σ gas')))
    | min_assign x a => some (update σ x ((σ.mem (σ.env x)) - (interp_aexp a σ gas')))
    | Stmt.assert b =>
      if interp_bexp b σ gas' then some σ else none
    | Stmt.return_s a =>
          let val := interp_aexp a σ gas'
          some {
            σ with ret := some val }
    | Stmt.store a_dest a_val =>
      let adresa := interp_aexp a_dest σ gas'
      let valoare := interp_aexp a_val σ gas'
      some (update_adresa σ adresa valoare)
    | void_call nume_f args =>
          match find_func nume_f σ.lista_f with
          | none => some σ
          | some fn =>
              let valori_args := args.map (fun a => interp_aexp a σ gas')
              let stare_locala := { σ with env := (fun _ => 0), ret := none }
              let perechi := List.zip fn.params valori_args

              let stare_gata := perechi.foldl (
                fun stare_curenta pereche =>
                  let nume := pereche.fst
                  let valoare := pereche.snd
                  update stare_curenta nume valoare
              ) stare_locala

              match interp_stmt fn.body stare_gata gas' with
              | none => none
              | some stare_dupa_executie =>
                  let stare_finala :=
                  { σ with
                      mem := stare_dupa_executie.mem,
                      next := stare_dupa_executie.next
                      output := stare_dupa_executie.output
                  }
                  some stare_finala
end

def run_program (funcs : List Func) (main_stmt : Stmt) : String × State :=
  let s_init := { State.gol with lista_f := funcs }
  match interp_stmt main_stmt s_init 10000 with
  | some s_final =>
      match s_final.ret with
      | some v => (s!"Program terminat valoarea finala este : {v}", s_final)
      | none => ("Program terminat nu are ceva de returnat ", s_final)
  | none => ("Error: S-a trecut peste limita gas", State.gol)

def eval_stmt (s : Stmt) : Int :=
  match interp_stmt s State.gol 1000 with
  | some st =>
      match st.ret with
      | some v => v
      | none => 0
  | none => -1

def test_aritmetica : Stmt :=
  Stmt.seq (Stmt.assign "x" (num 10))
  (Stmt.seq (Stmt.assign "y" (num 20))
  (Stmt.print (AExp.add (var "x") (var "y"))))

#eval (run_program [] test_aritmetica).2.output

def prog_factorial : Stmt :=
  Stmt.seq (Stmt.assign "r" (num 1))
  (Stmt.seq (Stmt.assign "i" (num 100))
  (Stmt.seq
    (Stmt.while (BExp.gt (var "i") (num 0))
      (Stmt.seq
        (Stmt.assign "r" (AExp.mul (var "r") (var "i")))
        (Stmt.decr "i")
      )
    )
    (Stmt.return_s (var "r"))
  ))

#eval (run_program [] prog_factorial).1

def func_swap : Func := {
  nume := "swap",
  params := ["p1", "p2"],
  body :=
    Stmt.seq (Stmt.assign "tmp" (deref (var "p1")))
    (Stmt.seq (Stmt.store (var "p1") (deref (var "p2")))
    (Stmt.store (var "p2") (var "tmp")))
}

def prog_swap_test : Stmt :=
  Stmt.seq (Stmt.assign "x" (num 100))
  (Stmt.seq (Stmt.assign "y" (num 200))
  (Stmt.seq
    (Stmt.void_call "swap" [addr "x", addr "y"]) -- Trimitem adresele
    (Stmt.return_s (var "x"))
  ))
#eval (run_program [func_swap] prog_swap_test).1

def fib_func : Func := {
  nume := "fib",
  params := ["n"],
  body :=
    Stmt.if (BExp.lteg (var "n") (num 1))
      (Stmt.return_s (var "n"))
      (Stmt.return_s (AExp.add
          (call "fib" [AExp.min (var "n") (num 1)])
          (call "fib" [AExp.min (var "n") (num 2)])
      ))
}

def test_fib : Stmt :=
  Stmt.print (call "fib" [num 6])

#eval (run_program [fib_func] test_fib).2.output

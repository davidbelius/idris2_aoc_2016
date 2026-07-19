module MyNat

import Data.Nat

-- day 5
public export
LTE_proofs_unique : {a, b : Nat} -> (0 p : LTE a b) -> (0 q : LTE a b) -> p = q
LTE_proofs_unique {a=0}    {b}      LTEZero      LTEZero      = Refl
LTE_proofs_unique {a=S a'} {b=S b'} (LTESucc p') (LTESucc q') = cong LTESucc $ LTE_proofs_unique p' q'


-- day 5
public export
lteSuccLeft0 : {a,b : Nat} -> ( 0 _ : LTE (S a) b) -> LTE a b
lteSuccLeft0 {a=0} _ = LTEZero
lteSuccLeft0 {a=S a',b = S b'} (LTESucc p) = LTESucc $ lteSuccLeft0 p

-- day 5
public export
0 plusZeroRightNeutral' : {a:Nat} -> a+0=a
plusZeroRightNeutral' {a} = plusZeroRightNeutral a

-- day 5
public export
0 plusCommutative' : {left, right: Nat} -> left + right = right + left
plusCommutative' = plusCommutative left right

-- day 5
public export
0 S_inj : {x,y : Nat} -> ( 0 _ : S x = S y ) -> x = y
S_inj Refl = Refl

-- day 5
public export
0 plusSuccRightSucc' : {a,b:Nat} -> S (a + b) = a + (S b)
plusSuccRightSucc' = plusSuccRightSucc a b

-- day 5
public export
0 plusAssociative' : {left, centre, right : Nat} -> left + (centre + right) = (left + centre) + right
plusAssociative' {left} {centre} {right} = plusAssociative left centre right

-- day 5
public export
0 multCommutative' : {left,right : Nat} -> left * right = right * left 
multCommutative' {left,right} = multCommutative left right

-- day 5
public export
0 S_a_plus_b_EQ_a_plus_Sb : {a,b : Nat} -> S (a + b) = a + (S b)
S_a_plus_b_EQ_a_plus_Sb {a=0}    = Refl
S_a_plus_b_EQ_a_plus_Sb {a=S a'} = cong S $ S_a_plus_b_EQ_a_plus_Sb {a=a'}

-- day 5
public export
0 one_times_EQ_a : {a : Nat} -> 1*a = a
one_times_EQ_a = let eq1 : ( 1*a = a + 0     ) := Refl
                     eq2 : (       a + 0 = a ) := plusCommutative'
                  in trans eq1 eq2

-- day 5
public export
0 IF_a_plus_b_eq_zero_THEN_a_eq_zero : {a,b : Nat} -> a + b = 0 -> (a=0,b=0)
IF_a_plus_b_eq_zero_THEN_a_eq_zero {a=0,b=0} _ = (Refl,Refl)
IF_a_plus_b_eq_zero_THEN_a_eq_zero {a=S a}   _ impossible
IF_a_plus_b_eq_zero_THEN_a_eq_zero {b=S b}   p = let p : ( a + S b = 0 )  := p
                                                     q : ( S (a + b) = 0) := trans S_a_plus_b_EQ_a_plus_Sb p
                                                  in void (absurd q)

-- day 5
public export
0 zeroProdProp : {a,b : Nat} -> a*b = 0 -> Either (a=0) (b=0)
zeroProdProp {a=0} _ = Left Refl
zeroProdProp {a=S a} p = let q : ( (S a)*b = b + a*b ) := Refl
                             r : ( b + a*b = 0       ) := trans (sym q) p
                          in Right $ fst $ IF_a_plus_b_eq_zero_THEN_a_eq_zero r
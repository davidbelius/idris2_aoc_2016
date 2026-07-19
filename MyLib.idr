module MyLib

import Data.List1
import Data.Vect
import Data.String
import Decidable.Equality
import Data.SortedMap

-- Day 4
public export
both : (a->b) -> (a,a) -> (b,b)
both f = bimap f f

-- Not used
public export
wordsBy : Char -> String -> List1 String
wordsBy delim = split (==delim)

-- Day 4
public export
breakOnLast : (Char -> Bool) -> String -> (String,String)
breakOnLast f = swap . (both reverse) . (break f) . reverse

-- Day 4
public export
unpackToVect : String -> (n ** Vect n Char)
unpackToVect s = let l = unpack s
                  in (length l ** fromList l)

-- Day 4
public export
parseNonNegative : String -> Maybe Int
parseNonNegative = parsePositive

-- day1
public export
parseNonNegativeCrash : String -> Int
parseNonNegativeCrash s = case parseNonNegative s of
                                 Just n  => n
                                 Nothing => assert_total $ idris_crash "no parse"

-- day 1
-- Scanl for List input and List1 ouput
public export
scanl : (b->a->b) -> b -> List a -> List1 b
scanl _ x [] = x ::: []
scanl f x (y::ys) = x ::: (forget $ scanl f (f x y) ys)


-- Day 4
public export
trim : Char -> String -> String
trim c = pack . filter (/=c) . unpack

-- day 1
public export
trimSpaces : String -> String
trimSpaces = trim ' '

-- day1 day2
public export
inRange : Ord t => t -> t -> t -> Bool
inRange a b x = (a<=x) && (x<=b)

public export
firstJust : (a->Maybe b) -> List a -> Maybe b
firstJust f [] = Nothing
firstJust f (x::xs) = case (f x) of 
                        Just res => Just res
                        Nothing  => firstJust f xs 

-- day 1
public export
firstPairwiseJust : (a->a->Maybe b) -> List a -> Maybe b
firstPairwiseJust f l = loop [] l
                        where loop : List a -> List a -> Maybe b
                              loop l1 []      = Nothing
                              loop l1 (x::xs) = case (firstJust (f x) l1) of
                                                   Just res => Just res
                                                   Nothing  => loop (l1++[x]) xs


hexDigits : Vect 16 Char
hexDigits = ['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']

-- day 2
public export
digitToHex : Fin 16 -> Char
digitToHex n = index n hexDigits

-- day 3
public export
NTuple : (n : Nat) -> Type -> Type
NTuple 0 _ = Void
NTuple 1 _ = Void
NTuple 2 t = (t,t)
NTuple (S (S (S n))) t = Pair t (NTuple (S (S n)) t)

-- day 3
public export
listToNTuple : (l : List t) -> {auto 0 p: LTE 2 (length l)} -> NTuple (length l) t
listToNTuple {p = LTESucc (LTESucc _)} []  impossible
listToNTuple {p = LTESucc (LTESucc _)} [x] impossible
listToNTuple [x,y]   = (x,y)
listToNTuple (x::rest@(_::_::_)) = (x,listToNTuple rest)

-- day 3
public export
listToNTupleMaybe : (n : Nat) -> {auto 0 _: LTE 2 n} -> List t -> Maybe (NTuple n t)
listToNTupleMaybe n l = case decEq (length l) n of
                            Yes Refl => Just (listToNTuple l)
                            No  _    => Nothing
-- day 3
public export
vectToNTuple : (Vect n t) -> {auto 0 p: LTE 2 n} -> NTuple n t
vectToNTuple {p = LTESucc (LTESucc _)} []  impossible
vectToNTuple {p = LTESucc (LTESucc _)} [x] impossible
vectToNTuple [x,y]   = (x,y)
vectToNTuple (x::rest@(_::_::_)) = (x,vectToNTuple rest)

-- day 3
namespace ListToNTuple
    export
    cast : (l : List t) -> {auto 0 p : LTE 2 (length l)} -> NTuple (length l) t
    cast = listToNTuple

-- day 3
namespace VectToNTuple
    export
    cast :  (Vect n t) -> {auto 0 p: LTE 2 n} -> NTuple n t
    cast = vectToNTuple

-- day 3
public export
listToVectMaybe : (n : Nat) -> List t ->  Maybe (Vect n t)
listToVectMaybe n l = case decEq (length l) n of
                        Yes Refl => Just (fromList l)
                        No  _    => Nothing

-- day 3
namespace ChunksOfList
    public export
    chunksOf : ( n : Nat ) -> {auto 0 p : LTE 1 n } -> List t -> List (List t)
    chunksOf n [] = []
    chunksOf n l  = (take n l) :: chunksOf n (drop n l)

-- day 3
namespace ChunksOfVect
    public export
    chunksOf : ( n : Nat )  -> {auto 0 _ : LTE 1 n } -> List t -> List (Vect n t)
    chunksOf n = (mapMaybe (listToVectMaybe n)) . (ChunksOfList.chunksOf n)

-- day 3
namespace ChunksOfNTuple
    public export
    chunksOf : ( n : Nat )  -> {auto 0 q : LTE 2 n } -> List t -> List (NTuple n t)
    chunksOf n = (mapMaybe (listToNTupleMaybe n)) . (ChunksOfList.chunksOf n {p = lteSuccLeft q})


-- day 4
public export
data Result t = Ok t | Err String

-- day 4
public export
isErr : Result t -> Bool
isErr (Ok  _) = False
isErr (Err _) = True

-- day 4
public export
getErrMsg : Result t -> Maybe String
getErrMsg (Err msg) = Just msg
getErrMsg (Ok _)    = Nothing

-- day 4
public export
getOk : Result t -> Maybe t
getOk (Err _)  = Nothing
getOk (Ok res) = Just res

-- day 4
public export
elemCounts : (Eq t, Ord t) => List t -> SortedMap t Int
elemCounts l = foldl (\acc,elem => insertWith (+) elem 1 acc) empty l

public export
-- day 5
trans3 : (0 _ : a = b) -> (0 _ : b = c) -> (0 _ : c = d) -> (a = d)
trans3 eq1 eq2 eq3 = trans (trans eq1 eq2) eq3

-- day 5
public export
restrict' : (n : Nat) -> { auto 0 p : NonZero n } -> Integer -> Fin n
restrict' 0     _ impossible
restrict' (S n) k = restrict n k
module MyLib

import Data.List1
import Data.Vect
import Data.String

-- day1
public export
parsePositiveCrash : String -> Int
parsePositiveCrash lenStr = case (Data.String.parsePositive lenStr) of
                              Just n  => n
                              Nothing => assert_total $ idris_crash "no parse"


-- day 1
-- Scanl for List input and List1 ouput
public export
scanl : (b->a->b) -> b -> List a -> List1 b
scanl _ x [] = x ::: []
scanl f x (y::ys) = x ::: (forget $ scanl f (f x y) ys)

-- day 1
public export
trimSpaces : String -> String
trimSpaces = pack . filter (/=' ') . unpack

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
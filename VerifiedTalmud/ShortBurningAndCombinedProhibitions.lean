import VerifiedTalmud.Catalog
import VerifiedTalmud.WhatCountsAsPartOfTheLeaven
/-! 58b:1, 58b:6. Abaye allows the sub-olive case. Rava’s minimum is two olives per handful and one per burning. In half-olive units a positive half below that minimum occurs only within the indicated range of whole measures. Contrast Rava’s separate counts with the two reports about the general prohibition. One report allows a single set of lashes and the other none because the prohibition lacks specificity. Only a zero input equalizes them. -/
namespace Talmud.ShortBurningAndCombinedProhibitions
open Catalog

def paragraph1 : List String := ["ויש", "הקטרה", "פחותה", "מכזית"]
def paragraph6 : List String := ["ואיכא", "דאמרי", "חדא", "נמי", "לא", "לקי", "דהא", "לא", "מיחד", "לאויה", "כלאו", "דחסימה:"]
def context58ap18 : List String := ["במאי", "קא", "מיפלגי", "אביי", "סבר", "יש", "קומץ", "פחות", "משני", "זיתים"]
def context58bp2 : List String := ["ורבא", "אמר", "אין", "קומץ", "פחות", "משני", "זיתים", "ואין", "הקטרה", "פחותה", "מכזית"]
def context58bp4 : List String := ["אביי", "אמר", "אין", "לוקין", "על", "לאו", "שבכללות"]
def context58bp5 : List String := ["איכא", "דאמרי", "חדא", "מיהא", "לקי"]
def context58bp3 : List String := ["איתמר", "המעלה", "משאור", "ומדבש", "על", "גבי", "המזבח", "אמר", "רבא", "לוקה", "משום", "שאור", "ולוקה", "משום", "דבש", "לוקה", "משום", "עירובי", "שאור", "ומשום", "עירובי", "דבש"]
def words : List String := paragraph1 ++ paragraph6

open WhatCountsAsPartOfTheLeaven
def reduced (specific singleAllowed : Bool) (charges : Nat) :=
  if specific then charges else if singleAllowed then min 1 charges else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context58ap18.drop 3).take 2 = ["אביי", "סבר"]) else
  if p = «rava» then decide ((context58bp2.drop 0).take 2 = ["ורבא", "אמר"]) else
  false

theorem belowOlive (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context58bp2.drop 7).take 4 = ["ואין", "הקטרה", "פחותה", "מכזית"] ∧
     (words.drop 0).take 4 = ["ויש", "הקטרה", "פחותה", "מכזית"]) ∧
    ((0 < part n ∧ part n < 2) ↔ 2 ≤ n ∧ n < 4) := by
  refine ⟨by decide, ?_⟩
  unfold part
  omega

theorem oneOrNone (n : Nat) :
    (inPassage «rava» = true ∧
     (context58bp4.drop 0).take 7 = ["אביי", "אמר", "אין", "לוקין", "על", "לאו", "שבכללות"] ∧
     (context58bp5.drop 2).take 3 = ["חדא", "מיהא", "לקי"] ∧
     (context58bp3.drop 9).take 6 = ["לוקה", "משום", "שאור", "ולוקה", "משום", "דבש"] ∧
     (words.drop 4).take 12 = ["ואיכא", "דאמרי", "חדא", "נמי", "לא", "לקי", "דהא", "לא", "מיחד", "לאויה", "כלאו", "דחסימה:"]) ∧
    (reduced false true n = reduced false false n ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [reduced] <;> omega

end Talmud.ShortBurningAndCombinedProhibitions

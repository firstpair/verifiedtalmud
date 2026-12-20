import VerifiedTalmud.Catalog
/-! 58a:15. In half-olive units Abaye divides a single olive, while Rava divides a handful measuring at least two olives. Any such handful produces a half at least one whole olive in size. In the two readings treat the first extension as covering a part in the respective unit. The second extension then changes coverage exactly for material in a mixture. -/
namespace Talmud.WhatCountsAsPartOfTheLeaven
open Catalog

def words : List String := ["ת\"ר", "שאור", "בל", "תקטירו", "אין", "לי", "אלא", "כולו", "מקצתו", "מנין", "תלמוד", "לומר", "כל", "עירובו", "מנין", "ת\"ל", "כי", "כל"]
def context58ap16 : List String := ["מאי", "קאמר", "אמר", "אביי", "הכי", "קאמר", "שאור", "בל", "תקטירו", "אין", "לי", "אלא", "כזית", "חצי", "זית", "מנין", "ת\"ל", "כל", "עירובו", "מנין", "ת\"ל", "כי", "כל"]
def context58ap17 : List String := ["רבא", "אמר", "הכי", "קאמר", "שאור", "בל", "תקטירו", "אין", "לי", "אלא", "קומץ", "חצי", "קומץ", "מנין", "תלמוד", "לומר", "כל", "עירובו", "מנין", "תלמוד", "לומר", "כי", "כל"]
def context58bp2 : List String := ["ורבא", "אמר", "אין", "קומץ", "פחות", "משני", "זיתים", "ואין", "הקטרה", "פחותה", "מכזית"]


def part (unitSize : Nat) := unitSize / 2
def covers (whole partWord mixtureWord mixed : Bool) :=
  (whole || partWord) && (!mixed || mixtureWord)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context58ap16.drop 2).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context58ap17.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem scales (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context58ap16.drop 12).take 4 = ["כזית", "חצי", "זית", "מנין"] ∧
     (context58ap17.drop 10).take 4 = ["קומץ", "חצי", "קומץ", "מנין"] ∧
     (context58bp2.drop 2).take 5 = ["אין", "קומץ", "פחות", "משני", "זיתים"] ∧
     (words.drop 1).take 9 = ["שאור", "בל", "תקטירו", "אין", "לי", "אלא", "כולו", "מקצתו", "מנין"]) ∧
    (4 ≤ n → part 2 = 1 ∧ 2 ≤ part n ∧ part 2 < part n) := by
  refine ⟨by decide, ?_⟩
  unfold part
  omega

theorem mixture (w m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 8 = ["תלמוד", "לומר", "כל", "עירובו", "מנין", "ת\"ל", "כי", "כל"]) ∧
    (covers w true true m ≠ covers w true false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

end Talmud.WhatCountsAsPartOfTheLeaven

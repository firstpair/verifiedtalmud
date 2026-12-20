import VerifiedTalmud.Catalog
/-! 5b:1. Use Rav Mattana’s objection about interpretive use to compare exclusive allocation with the double use allowed in bar Padda’s reply. The readings differ exactly when there is a reserved occurrence within the total. Take the transmitted count of twenty-nine as an input. If a positive number of those tokens also teach a law, total uses exceed tokens by precisely that number. This is not a fresh count of the biblical chapter. -/
namespace Talmud.CountingAndExpoundingTheSameWords
open Catalog

def words : List String := ["ובר", "פדא", "אמר", "לך", "ליכא", "חד", "מינהון", "דלאו", "לדרשא", "אלא", "מדההוא", "למניינא", "כולהו", "נמי", "למניינא"]
def context5ap18 : List String := ["ורב", "מתנא", "נמי", "נילף", "מנזיר", "נזרו"]
def context5ap19 : List String := ["אמר", "לך", "ההוא", "לדרשה", "(במדבר", "ו,", "ג)", "מיין", "ושכר", "יזיר", "לאסור", "יין", "מצוה", "כיין", "רשות", "(במדבר", "ו,", "ב)", "כי", "יפליא", "לנדור", "נדר", "נזיר", "להזיר", "מלמד", "שהנזירות", "חלה", "על", "נזירות"]
def context5ap17 : List String := ["בר", "פדא", "אמר", "כנגד", "נזיר", "נזרו", "האמורים", "בתורה", "ל'", "חסר", "אחת"]


def counted (allOccurrences reserved : Nat) (overlapAllowed : Bool) :=
  if overlapAllowed then allOccurrences else allOccurrences - reserved

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((words.drop 0).take 2 = ["ובר", "פדא"]) else
  if p = «rav-matenah» then decide ((context5ap18.drop 0).take 3 = ["ורב", "מתנא", "נמי"]) else
  false

theorem overlap (n r : Nat) :
    (inPassage «bar-padda» = true ∧
     inPassage «rav-matenah» = true ∧
     (context5ap19.drop 22).take 7 = ["נזיר", "להזיר", "מלמד", "שהנזירות", "חלה", "על", "נזירות"] ∧
     (words.drop 4).take 5 = ["ליכא", "חד", "מינהון", "דלאו", "לדרשא"]) ∧
    (r ≤ n → (counted n r true ≠ counted n r false ↔ 0 < r)) := by
  refine ⟨by decide, ?_⟩
  simp [counted] <;> omega

theorem allOccurrences (r : Nat) :
    (inPassage «bar-padda» = true ∧
     (context5ap17.drop 3).take 5 = ["כנגד", "נזיר", "נזרו", "האמורים", "בתורה"] ∧
     (words.drop 10).take 5 = ["מדההוא", "למניינא", "כולהו", "נמי", "למניינא"]) ∧
    (0 < r → r ≤ 29 → counted 29 r true + r > 29 ∧ counted 29 r false + r = 29) := by
  refine ⟨by decide, ?_⟩
  simp [counted] <;> omega

end Talmud.CountingAndExpoundingTheSameWords

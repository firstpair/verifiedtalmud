import VerifiedTalmud.Catalog
import VerifiedTalmud.UnqualifiedBeitKor
/-! 104b:9. Let true mean exact. Under the last-expression rule a later qualification absorbs deviations up to a quarter-kav, measured in sixteenths per sea. Ben Nanas completes the converse on the next page. With full adjustment above the tolerance the order changes the result just for positive discrepancies within it. -/
namespace Talmud.TheOrderOfTheTwoLandTerms
open Catalog

def words : List String := ["מתני׳", "מדה", "בחבל", "אני", "מוכר", "לך", "הן", "חסר", "הן", "יתר", "בטל", "הן", "חסר", "הן", "יתר", "מדה", "בחבל", "הן", "חסר", "הן", "יתר", "מדה", "בחבל"]
def context105ap1 : List String := ["בטל", "מדה", "בחבל", "הן", "חסר", "הן", "יתר", "דברי", "בן", "ננס:"]


def lastTerm (_first second : Bool) := second
def settlement (a b : Bool) (gap : Nat) := UnqualifiedBeitKor.demand (lastTerm a b) gap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-nannas» then decide ((context105ap1.drop 7).take 3 = ["דברי", "בן", "ננס:"]) else
  false

theorem qualified (k : Nat) :
    ((words.drop 1).take 9 = ["מדה", "בחבל", "אני", "מוכר", "לך", "הן", "חסר", "הן", "יתר"] ∧
     (words.drop 10).take 7 = ["בטל", "הן", "חסר", "הן", "יתר", "מדה", "בחבל"]) ∧
    (k ≤ 4 → settlement true false k = 0) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [settlement, lastTerm, UnqualifiedBeitKor.demand, FullAdjustmentOfExcessLand.restore, h]

theorem reversed (k : Nat) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 17).take 6 = ["הן", "חסר", "הן", "יתר", "מדה", "בחבל"]) ∧
    ((settlement false true k ≠ settlement true false k ↔ 0 < k ∧ k ≤ 4)) := by
  refine ⟨by decide, ?_⟩
  simp [settlement, lastTerm, UnqualifiedBeitKor.demand, FullAdjustmentOfExcessLand.restore] <;> omega

end Talmud.TheOrderOfTheTwoLandTerms

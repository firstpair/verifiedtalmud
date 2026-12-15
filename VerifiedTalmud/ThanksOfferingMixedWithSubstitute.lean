import VerifiedTalmud.Catalog
/-! 5b:8–9. The first flag marks offering it with the bread, the second and third that the animal may be the thanks offering or the substitute. When both remain possible, neither way is safe. The flags are as before. Without bread is safe only if it is surely not the thanks offering. -/
namespace Talmud.ThanksOfferingMixedWithSubstitute
open Catalog

def paragraph8 : List String := ["דתני", "רבי", "חייא", "תודה", "שנתערבה", "בתמורתה", "ומתה", "אחת", "מהן", "חברתה", "אין", "לה", "תקנה"]
def paragraph9 : List String := ["היכי", "ליעביד", "ליקרבה", "וליקריב", "לחם", "בהדה", "דלמא", "תמורה", "היא", "ליקרבה", "בלא", "לחם", "דלמא", "תודה", "היא"]

def words : List String := paragraph8 ++ paragraph9
abbrev safeOption (withBread mayBeThanks mayBeSubstitute : Bool) : Bool := (withBread && !mayBeSubstitute) || (!withBread && !mayBeThanks)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["דתני", "רבי", "חייא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 9).take 4 = ["חברתה", "אין", "לה", "תקנה"]) ∧
    (safeOption b true true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 22).take 6 = ["ליקרבה", "בלא", "לחם", "דלמא", "תודה", "היא"]) ∧
    (safeOption false false s = true ∧ safeOption false true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThanksOfferingMixedWithSubstitute

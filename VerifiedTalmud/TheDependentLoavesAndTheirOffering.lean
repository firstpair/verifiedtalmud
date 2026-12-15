import VerifiedTalmud.Catalog
/-! 13b:8–9. The bread accompanies this particular offering. Remaining bread does not by itself obligate another offering. Hold the failure of the blood rite fixed. The revised account needs both the earlier consecrating act and the subsequent spill to explain why ordinary redemption is unavailable here. -/
namespace Talmud.TheDependentLoavesAndTheirOffering
open Catalog

def paragraph8 : List String := ["ונייתי", "זבח", "אחר", "ונשחוט", "דאמר", "זו", "תודה", "וזו", "לחמה", "וכדרבה", "דאמר", "רבה", "אבד", "הלחם", "מביא", "לחם", "אחר", "אבדה", "תודה", "אין", "מביא", "תודה", "אחרת", "מ\"ט", "לחם", "גלל", "תודה", "ואין", "תודה", "גלל", "לחם"]
def paragraph9 : List String := ["וניפרקינהו", "ונפקינהו", "לחולין", "אלא", "לעולם", "שנשחט", "עליהן", "הזבח", "ונשפך", "הדם"]

def words : List String := paragraph8 ++ paragraph9
inductive Lost where | bread | offering deriving DecidableEq
open Lost
abbrev replaced (l : Lost) := l = bread
abbrev stillBound (slaughtered spilled : Bool) := slaughtered && spilled

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 4 = ["זו", "תודה", "וזו", "לחמה"] ∧
     (words.drop 10).take 13 = ["דאמר", "רבה", "אבד", "הלחם", "מביא", "לחם", "אחר", "אבדה", "תודה", "אין", "מביא", "תודה", "אחרת"]) ∧
    (replaced bread ∧ ¬ replaced offering) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 24).take 7 = ["לחם", "גלל", "תודה", "ואין", "תודה", "גלל", "לחם"] ∧
     (words.drop 31).take 3 = ["וניפרקינהו", "ונפקינהו", "לחולין"] ∧
     (words.drop 34).take 7 = ["אלא", "לעולם", "שנשחט", "עליהן", "הזבח", "ונשפך", "הדם"]) ∧
    (stillBound s true ≠ stillBound false true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheDependentLoavesAndTheirOffering

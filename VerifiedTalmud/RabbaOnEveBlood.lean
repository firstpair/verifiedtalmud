import VerifiedTalmud.Catalog
/-! 8b:19–20. Model only the two restrictions here. For the preceding mixed blood case a single thrust suffices without imposing the proposed extra decree. Apply the separate eve restriction to a bird slaughtered before the Festival. Passing the action count alone cannot remove it. -/
namespace Talmud.RabbaOnEveBlood
open Catalog

def paragraph19 : List String := ["פשיטא", "מהו", "דתימא", "נגזר", "דקירה", "אחת", "אטו", "שתי", "דקירות", "קמ\"ל"]
def paragraph20 : List String := ["אמר)", "רבה", "שחט", "צפור", "מערב", "יו\"ט", "אין", "מכסין", "אותו", "ביו\"ט"]

def words : List String := paragraph19 ++ paragraph20
abbrev survives (eve single : Bool) := !eve && single

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 1 = ["רבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 7 = ["נגזר", "דקירה", "אחת", "אטו", "שתי", "דקירות", "קמ\"ל"]) ∧
    (survives false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 9 = ["רבה", "שחט", "צפור", "מערב", "יו\"ט", "אין", "מכסין", "אותו", "ביו\"ט"]) ∧
    (survives true s = false ∧ (survives false s ≠ survives true s ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbaOnEveBlood

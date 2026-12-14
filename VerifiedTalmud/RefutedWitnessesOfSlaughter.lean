import VerifiedTalmud.Catalog
/-! 75b:8–9. Payments are in multiples of the animal’s value: the thief pays double, the refuted witnesses three, together the fivefold payment for an ox. The witnesses pay double; the thief pays three for an ox and two for a sheep, so the totals are five and four. -/
namespace Talmud.RefutedWitnessesOfSlaughter
open Catalog

def paragraph8 : List String := ["לימא", "כתנאי", "היו", "שנים", "מעידין", "שגנב", "והיו", "שנים", "מעידים", "אותו", "שטבח", "ומכר", "הוזמו", "עדי", "גניבה", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה"]
def paragraph9 : List String := ["הוזמו", "עדי", "טביחה", "הוא", "משלם", "תשלומי", "כפל", "והן", "משלמין", "תשלומי", "שלשה", "משום", "סומכוס", "אמרו", "הן", "משלמין", "תשלומי", "כפל", "והוא", "משלם", "תשלומי", "שלשה", "לפר", "ושנים", "לאיל"]

def words : List String := paragraph8 ++ paragraph9
abbrev totalPaid (thiefPays witnessesPay : Nat) : Nat := thiefPays + witnessesPay

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 31).take 3 = ["משום", "סומכוס", "אמרו"]) else
  false

theorem textualCase (t w : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 23).take 8 = ["הוא", "משלם", "תשלומי", "כפל", "והן", "משלמין", "תשלומי", "שלשה"]) ∧
    (t = 2 → w = 3 → totalPaid t w = 5) := by
  refine ⟨by decide, ?_⟩
  unfold totalPaid
  omega

theorem consequence  :
    (inPassage «sumkhos» = true ∧
     (words.drop 38).take 7 = ["והוא", "משלם", "תשלומי", "שלשה", "לפר", "ושנים", "לאיל"]) ∧
    (totalPaid 3 2 = 5 ∧ totalPaid 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RefutedWitnessesOfSlaughter

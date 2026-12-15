import VerifiedTalmud.Catalog
/-! 42b:5–6. For harvest-ready improvement, use the explanation transmitted by Rav Nahman. The partner receives a share of the enhancement in either type of field. Compare with an uninvited planter who receives only expenses in a field not ordinarily planted. Assume the customary field permits sharing the increase. -/
namespace Talmud.PartnerAsAnAuthorizedImprover
open Catalog

def paragraph5 : List String := ["גופא", "אמר", "שמואל", "שותף", "כיורד", "ברשות", "דמי", "מאי", "קמ\"ל", "שותפות", "אין", "לו", "חזקה", "לימא", "שותף", "אין", "לו", "חזקה"]
def paragraph6 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לומר", "שנוטל", "בשבח", "המגיע", "לכתפים", "בשדה", "שאינה", "עשויה", "ליטע", "כשדה", "העשויה", "ליטע:"]

def words : List String := paragraph5 ++ paragraph6
abbrev receivesIncrease (partner customary : Bool) := partner || customary

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 22).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 3).take 4 = ["שותף", "כיורד", "ברשות", "דמי"] ∧
     (words.drop 25).take 5 = ["לומר", "שנוטל", "בשבח", "המגיע", "לכתפים"]) ∧
    (receivesIncrease true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 30).take 7 = ["בשדה", "שאינה", "עשויה", "ליטע", "כשדה", "העשויה", "ליטע:"]) ∧
    (receivesIncrease true c ≠ receivesIncrease false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PartnerAsAnAuthorizedImprover

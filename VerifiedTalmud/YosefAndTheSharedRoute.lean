import VerifiedTalmud.Catalog
/-! 41b:3–4. Use the common route in Rav Yosef’s example as the setting for a disputed source classification. The modeled consequence can distinguish the classifications only inside that setting. No clinical inference is intended. Both positions are attached to the same factual description. There can be no function of that shared description alone that identifies which of the opposing positions is being applied. -/
namespace Talmud.YosefAndTheSharedRoute
open Catalog

def paragraph3 : List String := ["אלא", "אמר", "רב", "יוסף", "כגון", "שיצא", "ולד", "ודם", "דרך", "דופן"]
def paragraph4 : List String := ["ובמקור", "מקומו", "טמא", "קמיפלגי", "מר", "סבר", "מקור", "מקומו", "טמא", "ומ\"ס", "מקור", "מקומו", "טהור"]

def words : List String := paragraph3 ++ paragraph4
def affected (sameRoute sourceImpure : Bool) := sameRoute && sourceImpure

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 6 = ["כגון", "שיצא", "ולד", "ודם", "דרך", "דופן"] ∧
     (words.drop 10).take 4 = ["ובמקור", "מקומו", "טמא", "קמיפלגי"]) ∧
    (affected s false ≠ affected s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 9 = ["מר", "סבר", "מקור", "מקומו", "טמא", "ומ\"ס", "מקור", "מקומו", "טהור"] ∧
     (words.drop 4).take 6 = ["כגון", "שיצא", "ולד", "ודם", "דרך", "דופן"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ p, f true = affected true p) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.YosefAndTheSharedRoute

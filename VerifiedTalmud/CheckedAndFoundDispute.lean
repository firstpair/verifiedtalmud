import VerifiedTalmud.Catalog
/-! 25b:14. The flags record that the animal was examined and that the matter was found. The dispute is aligned with that of Rabbi and Rabban Shimon ben Gamliel, the latter cited by abbreviation. -/
namespace Talmud.CheckedAndFoundDispute
open Catalog

def words : List String := ["ר'", "אסי", "אמר", "רבי", "יוחנן", "מחלוקת", "כשבדק", "ומצא", "וקמיפלגי", "בפלוגתא", "דרבי", "ור\"ש", "בן", "גמליאל"]

abbrev disputed (checked found : Bool) := checked && found

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 1).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 3 = ["מחלוקת", "כשבדק", "ומצא"]) ∧
    (disputed c f = true ↔ c = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 3 = ["וקמיפלגי", "בפלוגתא", "דרבי"]) ∧
    (disputed c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CheckedAndFoundDispute

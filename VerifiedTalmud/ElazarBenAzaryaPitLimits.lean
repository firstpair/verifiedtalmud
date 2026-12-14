import VerifiedTalmud.Catalog
/-! 4b:12. The flags record a depth of three, a height of three, and placement on rock. The three conditions are alternatives. -/
namespace Talmud.ElazarBenAzaryaPitLimits
open Catalog

def words : List String := ["רבי", "אלעזר", "בן", "עזריה", "אוסר", "עד", "שיעמיק", "שלשה", "או", "עד", "שיגביה", "שלשה", "או", "עד", "שיתן", "על", "הסלע"]

abbrev allowed (deep high rock : Bool) := deep || high || rock

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 1).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (d h r : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 5).take 12 = ["עד", "שיעמיק", "שלשה", "או", "עד", "שיגביה", "שלשה", "או", "עד", "שיתן", "על", "הסלע"]) ∧
    (allowed d h r = false ↔ d = false ∧ h = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> cases r <;> decide

theorem consequence (h r : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 5).take 3 = ["עד", "שיעמיק", "שלשה"]) ∧
    (allowed true h r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.ElazarBenAzaryaPitLimits

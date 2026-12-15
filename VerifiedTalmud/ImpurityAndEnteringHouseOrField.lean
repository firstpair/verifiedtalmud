import VerifiedTalmud.Catalog
/-! 42b:9–10. The flags mark entering a house with a corpse and being already impure. Rabbi Yoḥanan says the double liability is when he was pure and entered a house. The flags mark being in a field and touching a corpse there. Then entering adds nothing. -/
namespace Talmud.ImpurityAndEnteringHouseOrField
open Catalog

def paragraph9 : List String := ["טומאה", "וביאה", "נמי", "הא", "מיטמא", "וקאי", "אמר", "רבי", "יוחנן", "כאן", "בבית"]
def paragraph10 : List String := ["כאן", "בשדה"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableTwice (inHouse alreadyImpure : Bool) : Bool := inHouse && !alreadyImpure
abbrev liableOnce (inField : Bool) (touching : Bool) : Bool := inField && touching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  false

theorem textualCase (h a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["אמר", "רבי", "יוחנן", "כאן", "בבית"]) ∧
    (liableTwice h a = true ↔ h = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (f t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 2 = ["כאן", "בשדה"]) ∧
    (liableOnce f t = true ↔ f = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

end Talmud.ImpurityAndEnteringHouseOrField

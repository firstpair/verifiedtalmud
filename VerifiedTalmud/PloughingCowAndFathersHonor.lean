import VerifiedTalmud.Catalog
/-! 111b:7. The second flag marks an animal the father was seen working with. Rabbi taught this to his son Rabbi Shimon. The first flag marks real property, which the mishna states outright. -/
namespace Talmud.PloughingCowAndFathersHonor
open Catalog

def words : List String := ["והא", "מתני", "ליה", "רבי", "לרבי", "שמעון", "בריה", "לא", "דבר", "שיש", "בו", "אחריות", "ממש", "אלא", "אפילו", "פרה", "וחורש", "בה", "חמור", "ומחמר", "אחריו", "חייבין", "להחזיר", "מפני", "כבוד", "אביהן"]

abbrev mustReturn (land knownAnimal : Bool) := land || knownAnimal

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["ליה", "רבי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 4).take 3 = ["לרבי", "שמעון", "בריה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 14).take 9 = ["אפילו", "פרה", "וחורש", "בה", "חמור", "ומחמר", "אחריו", "חייבין", "להחזיר"]) ∧
    (mustReturn false k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 7).take 6 = ["לא", "דבר", "שיש", "בו", "אחריות", "ממש"]) ∧
    (mustReturn true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PloughingCowAndFathersHonor

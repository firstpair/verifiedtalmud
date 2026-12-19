import VerifiedTalmud.Catalog
/-! 55a:6–7. Pure. Teeth, hair, nails. -/
namespace Talmud.CrumbledCorpseFlesh
open Catalog

def paragraph6 : List String := ["מיתיבי", "בשר", "המת", "שהופרך", "טהור", "התם", "דאקמח", "והוי", "עפרא"]
def paragraph7 : List String := ["מיתיבי", "כל", "שבמת", "מטמא", "חוץ", "מן", "השינים", "והשער", "והצפורן", "ובשעת", "חבורן", "הכל", "טמא"]

def words : List String := paragraph6 ++ paragraph7
abbrev pure5109 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["בשר", "המת", "שהופרך", "טהור"]) ∧
    (pure5109 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["חוץ", "מן", "השינים", "והשער", "והצפורן"]) ∧
    (pure5109 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrumbledCorpseFlesh

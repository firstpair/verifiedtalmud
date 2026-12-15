import VerifiedTalmud.Catalog
/-! 20b:1. The first component records raised letters for either object. The second component records pressure from the opposite side on the frontplate. Matching the full pair requires matching the object. -/
namespace Talmud.TheLimitedAnalogyToGoldDinars
open Catalog

def words : List String := ["הא", "בעינא", "מכתב", "וליכא", "כדינרי", "זהב", "ולא", "כדינרי", "זהב", "כדינרי", "זהב", "דבולט", "ולא", "כדינרי", "זהב", "דאילו", "התם", "מגואי", "והכא", "מאבראי"]

abbrev features (plate : Bool) := (true, plate)

theorem textualCase (p : Bool) :
    ((words.drop 9).take 3 = ["כדינרי", "זהב", "דבולט"]) ∧
    ((features p).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 15).take 5 = ["דאילו", "התם", "מגואי", "והכא", "מאבראי"]) ∧
    (features a = features b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheLimitedAnalogyToGoldDinars

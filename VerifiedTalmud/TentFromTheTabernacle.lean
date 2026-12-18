import VerifiedTalmud.Catalog
/-! 21a:1. The flags say whether the tent is man-made and whether one follows the Rabbis. The repetition includes all. -/
namespace Talmud.TentFromTheTabernacle
open Catalog

def words : List String := ["יליף", "אהל", "אהל", "ממשכן", "כתיב", "הכא", "(במדבר", "יט,", "יד)", "זאת", "התורה", "אדם", "כי", "ימות", "באהל", "וכתיב", "התם", "(שמות", "מ,", "יט)", "ויפרש", "את", "האהל", "על", "המשכן", "מה", "להלן", "בידי", "אדם", "אף", "כאן", "בידי", "אדם", "ורבנן", "אהל", "אהל", "ריבה"]

abbrev transmits3115 (manMade rabbis : Bool) : Bool := manMade || rabbis

theorem textualCase  :
    ((words.drop 0).take 4 = ["יליף", "אהל", "אהל", "ממשכן"]) ∧
    (transmits3115 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["ורבנן", "אהל", "אהל", "ריבה"]) ∧
    (transmits3115 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TentFromTheTabernacle

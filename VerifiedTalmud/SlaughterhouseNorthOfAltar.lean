import VerifiedTalmud.Catalog
/-! 30b:8. North. Eight. -/
namespace Talmud.SlaughterhouseNorthOfAltar
open Catalog

def words : List String := ["מי", "שזכה", "בתמיד", "משכו", "והולך", "בבית", "המטבחיים", "ומי", "שזכו", "באברים", "הולכין", "עמו", "בית", "המטבחיים", "היה", "לצפונו", "של", "מזבח", "ועליו", "ח'", "עמודים", "ננסים", "ורבעים", "של", "ארז", "על", "גביהן", "ואנקלאות", "של", "ברזל", "היו", "קבועין", "בהן", "וג'", "סדרים", "לכל", "אחד", "ואחד", "שבהן", "תולין", "ומפשיטין", "על", "שולחנות", "של", "שיש", "שבין", "העמודים"]

abbrev pillars5567 : Nat := 8

theorem textualCase  :
    ((words.drop 12).take 6 = ["בית", "המטבחיים", "היה", "לצפונו", "של", "מזבח"]) ∧
    (pillars5567 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["ועליו", "ח'", "עמודים", "ננסים"]) ∧
    (pillars5567 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterhouseNorthOfAltar

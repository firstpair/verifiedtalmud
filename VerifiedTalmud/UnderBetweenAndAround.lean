import VerifiedTalmud.Catalog
/-! 82a:9. He acquires ground. Under, between and outside. -/
namespace Talmud.UnderBetweenAndAround
open Catalog

def words : List String := ["קנה", "שלשה", "קנה", "קרקע:", "וכמה", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הרי", "זה", "קנה", "תחתיהן", "וביניהן", "וחוצה", "להן"]

abbrev acquired3399 : List String := ["under","between","outside"]

theorem textualCase  :
    ((words.drop 0).take 4 = ["קנה", "שלשה", "קנה", "קרקע:"]) ∧
    (acquired3399.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["הרי", "זה", "קנה", "תחתיהן", "וביניהן", "וחוצה", "להן"]) ∧
    (acquired3399.head? = some "under") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnderBetweenAndAround

import VerifiedTalmud.Catalog
/-! 11b:6. Asked. Taught. -/
namespace Talmud.FrankincenseWithBread
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא", "כיון", "דבהדי", "לחם", "אתיא", "כאשר", "על", "המנחה", "דמיא", "קמ\"ל"]

abbrev separate5231 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["פשיטא"]) ∧
    (separate5231 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 9 = ["כיון", "דבהדי", "לחם", "אתיא", "כאשר", "על", "המנחה", "דמיא", "קמ\"ל"]) ∧
    (separate5231 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FrankincenseWithBread

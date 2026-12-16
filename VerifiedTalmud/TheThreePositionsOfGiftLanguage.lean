import VerifiedTalmud.Catalog
/-! 129a:3. In the examples supplied in the next paragraph true denotes gift language and false denotes inheritance. The first instruction includes a gift before the inheritance clause. The middle example places the gift between two inheritance clauses. The last example places it after one. Both contain an express gift. -/
namespace Talmud.TheThreePositionsOfGiftLanguage
open Catalog

def words : List String := ["המחלק", "נכסיו", "על", "פיו", "ריבה", "לאחד", "ומיעט", "לאחד", "כו':", "היכי", "דמי", "מתנה", "בתחלה", "היכי", "דמי", "באמצע", "היכי", "דמי", "בסוף"]

abbrev gift489 (clauses : List Bool) := clauses.contains true

theorem textualCase  :
    ((words.drop 9).take 4 = ["היכי", "דמי", "מתנה", "בתחלה"]) ∧
    (gift489 [true,false] = true ∧ gift489 [false] = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["היכי", "דמי", "באמצע", "היכי", "דמי", "בסוף"]) ∧
    (gift489 [false,true,false] = true ∧ gift489 [false,true] = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreePositionsOfGiftLanguage

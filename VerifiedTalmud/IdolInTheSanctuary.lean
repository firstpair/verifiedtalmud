import VerifiedTalmud.Catalog
/-! 7a:19. Not enough for Israel. Lowered the high, raised the low. -/
namespace Talmud.IdolInTheSanctuary
open Catalog

def words : List String := ["אמר", "להן", "לא", "זאת", "להן", "לישראל", "שהשפילו", "את", "הגבוה", "והגביהו", "את", "השפל", "והעמידו", "צלם", "בהיכל"]

abbrev reversed3640 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אמר", "להן", "לא", "זאת", "להן", "לישראל"]) ∧
    (reversed3640 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["שהשפילו", "את", "הגבוה", "והגביהו", "את", "השפל"]) ∧
    (reversed3640 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolInTheSanctuary

import VerifiedTalmud.Catalog
/-! 39a:1. Shook. Do not take God’s name in vain. -/
namespace Talmud.TheWorldShook
open Catalog

def words : List String := ["שכל", "העולם", "כולו", "נזדעזע", "בשעה", "שאמר", "הקב\"ה", "בסיני", "(שמות", "כ,", "ו)", "לא", "תשא", "את", "שם", "ה'", "אלהיך", "לשוא"]

abbrev shook3951 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["שכל", "העולם", "כולו", "נזדעזע"]) ∧
    (shook3951 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["לא", "תשא", "את", "שם", "ה'", "אלהיך", "לשוא"]) ∧
    (shook3951 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWorldShook

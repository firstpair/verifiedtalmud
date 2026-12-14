import VerifiedTalmud.Catalog
/-! 54a:1. The first flag marks the gullet rather than the windpipe, the second a hole of at least an issar. The gullet is a tereifa with any perforation, the windpipe only at an issar. For clawing, any amount suffices in both, because the venom burns; so a windpipe clawed slightly is a tereifa though such a perforation would not be. -/
namespace Talmud.ClawingGulletOrWindpipe
open Catalog

def words : List String := ["וושט", "נקובתו", "במשהו", "דרוסתו", "במשהו", "קנה", "נקובתו", "בכאיסר", "דרוסתו", "בכמה", "בתר", "דבעיא", "הדר", "פשטה", "אחד", "זה", "ואחד", "זה", "במשהו", "מאי", "טעמא", "זיהריה", "מקלא", "קלי", "ואזיל"]

abbrev perforatedTreifa (isGullet atLeastIssar : Bool) : Bool := isGullet || atLeastIssar
abbrev clawedTreifa (isGullet anyAmount : Bool) : Bool := anyAmount

theorem textualCase (i : Bool) :
    ((words.drop 5).take 3 = ["קנה", "נקובתו", "בכאיסר"]) ∧
    (perforatedTreifa true i = true ∧ perforatedTreifa false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (g : Bool) :
    ((words.drop 14).take 5 = ["אחד", "זה", "ואחד", "זה", "במשהו"]) ∧
    (clawedTreifa g true = true ∧ (perforatedTreifa g false = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ClawingGulletOrWindpipe

import VerifiedTalmud.Catalog
/-! 14b:24. Preserve the patronymic and venue in the source. The wording alone does not distinguish the two numbered Elazar ben Tzadok entries. Model a threshold in abstract time units. This opening question supplies no value for it and the continuation is on the next folio. -/
namespace Talmud.TheUshaQuestionAboutElapsedTime
open Catalog

def words : List String := ["מיתיבי", "איזהו", "אחר", "זמן", "דבר", "זה", "שאל", "רבי", "אלעזר", "ברבי", "צדוק", "לפני", "חכמים", "באושא", "ואמר", "להם"]

abbrev afterTime (boundary elapsed : Nat) := boundary ≤ elapsed

theorem textualCase  :
    ((words.drop 1).take 3 = ["איזהו", "אחר", "זמן"] ∧
     (words.drop 6).take 8 = ["שאל", "רבי", "אלעזר", "ברבי", "צדוק", "לפני", "חכמים", "באושא"]) ∧
    ((words.drop 7).take 7 = ["רבי","אלעזר","ברבי","צדוק","לפני","חכמים","באושא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b t : Nat) :
    ((words.drop 1).take 3 = ["איזהו", "אחר", "זמן"]) ∧
    (a ≤ b → ((afterTime a t ∧ ¬ afterTime b t) ↔ a ≤ t ∧ t < b)) := by
  refine ⟨by decide, ?_⟩
  unfold afterTime; omega

end Talmud.TheUshaQuestionAboutElapsedTime

import VerifiedTalmud.Catalog
/-! 31a:1. Use the specified procedure for the daily offering as a sequence of requirements. Breaking the leg fails it even if the animal can be suspended. Encode the narrated order by strict stages for piercing, hanging and flaying down to the breast. There must be an intervening stage before the last operation. -/
namespace Talmud.HangingTheDailyOffering
open Catalog

def words : List String := ["לא", "היה", "שובר", "בו", "את", "הרגל", "אלא", "נוקבו", "מתוך", "ערקובו", "ותולה", "בו"]
def context31ap2 : List String := ["היה", "מפשיט", "ויורד", "עד", "שמגיע", "לחזה", "הגיע", "לחזה", "חתך", "את", "הראש", "ונתנו", "למי", "שזכה", "בו", "חתך", "את", "הכרעים", "ונתנן", "למי", "שזכה", "בהן", "מרק", "את", "ההפשט", "קרע", "את", "הלב", "והוציא", "את", "דמו"]


def ready (broken pierced hung : Bool) := !broken && pierced && hung

theorem legIntact (b p : Bool) :
    ((words.drop 0).take 6 = ["לא", "היה", "שובר", "בו", "את", "הרגל"]) ∧
    (ready b p true = false ↔ b = true ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem beforeFlaying (pierce hang flay : Nat) :
    ((context31ap2.drop 0).take 6 = ["היה", "מפשיט", "ויורד", "עד", "שמגיע", "לחזה"] ∧
     (words.drop 7).take 5 = ["נוקבו", "מתוך", "ערקובו", "ותולה", "בו"]) ∧
    (pierce < hang → hang < flay → pierce + 2 ≤ flay) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HangingTheDailyOffering

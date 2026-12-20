import VerifiedTalmud.Catalog
/-! 151a:11. For oiling and washing use the same stated condition concerning movement of a limb. Incidental movement would change the result even with the same purpose. The sand is described as delaying a change. In the jaw and beam analogies use displacement downward as the coordinate. Prevent further displacement without raising the object. -/
namespace Talmud.SupportWithoutRaising
open Catalog

def words : List String := ["מתני׳", "עושין", "כל", "צרכי", "המת", "סכין", "ומדיחין", "אותו", "ובלבד", "שלא", "יזיז", "בו", "אבר", "שומטין", "את", "הכר", "מתחתיו", "ומטילין", "אותו", "על", "החול", "בשביל"]
def context151bp1 : List String := ["שימתין", "קושרין", "את", "הלחי", "לא", "שיעלה", "אלא", "שלא", "יוסיף", "וכן", "קורה", "שנשברה", "סומכין", "אותה", "בספסל", "או", "בארוכות", "המטה", "לא", "שתעלה", "אלא", "שלא", "תוסיף:"]


def stabilizes (before after : Nat) := decide (after ≤ before ∧ before ≤ after)

theorem preservePosition (o w moves : Bool) :
    ((words.drop 5).take 8 = ["סכין", "ומדיחין", "אותו", "ובלבד", "שלא", "יזיז", "בו", "אבר"]) ∧
    (((o || w) && !moves) ≠ (o || w) ↔ moves = true ∧ (o = true ∨ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> cases moves <;> decide

theorem maintenance (b a : Nat) :
    ((context151bp1.drop 0).take 1 = ["שימתין"] ∧
     (context151bp1.drop 1).take 8 = ["קושרין", "את", "הלחי", "לא", "שיעלה", "אלא", "שלא", "יוסיף"] ∧
     (context151bp1.drop 9).take 3 = ["וכן", "קורה", "שנשברה"] ∧
     (context151bp1.drop 18).take 5 = ["לא", "שתעלה", "אלא", "שלא", "תוסיף:"] ∧
     (words.drop 13).take 9 = ["שומטין", "את", "הכר", "מתחתיו", "ומטילין", "אותו", "על", "החול", "בשביל"]) ∧
    (stabilizes b a = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [stabilizes] <;> omega

end Talmud.SupportWithoutRaising

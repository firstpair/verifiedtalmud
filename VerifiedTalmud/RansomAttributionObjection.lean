import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 43b:15-17. Abaye compares Rabbi Yohanan’s inclusion with Resh Lakish’s exemption and the answer questions crossing authorities.
MODEL: Assume the proposed parallel p would give Rabbi Yohanan the analogous fine f. Resh Lakish denies the fine. Let u additionally demand unanimity. Neither the analogy nor unanimity is presupposed.
-/
namespace Talmud.RansomAttributionObjection
open Catalog

def test (v w : Person) (p f u : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ ((p → f) ∧ (u → ¬f))

def attribution15 : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "כופר", "מה", "ת\"ל", "(שמות", "כא,", "ל)", "אם", "כופר", "לרבות", "כופר", "שלא", "בכוונה", "ככופר", "בכוונה"]
def attribution16 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "עבד", "נמי", "מה", "ת\"ל", "(שמות", "כא,", "לב)", "אם", "עבד", "לרבות", "עבד", "שלא", "בכוונה", "כעבד", "בכוונה", "וכי", "תימא", "הכי", "נמי", "והאמר", "ריש", "לקיש", "שור", "שהמית", "את", "העבד", "שלא", "בכוונה", "פטור", "משלשים", "שקלים"]

def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((attribution15.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «abaye» then decide ((attribution16.drop 1).take 1 = ["אביי"]) else
  false

theorem criterion (p f u : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» p f u) :
    (participant «rav-dimi» = true ∧
     participant «abaye» = true) ∧
    (¬(p ∧ u) ∧ (p → test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» p f False)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (p u : Prop) :
    (participant «rav-dimi» = true ∧
     participant «abaye» = true) ∧
    (test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» p True u ∧ test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» p False u ↔ ¬p ∧ ¬u) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.RansomAttributionObjection

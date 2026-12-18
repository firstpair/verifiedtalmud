import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 32a:12-13. Rabbi’s measure-for-measure warning and the adjacent teaching about refraining give implications in opposite cases.
MODEL: Let d denote divining, h harm and a admission to the inner partition. The second implication belongs to the adjacent teaching of Ahava. This is a logical comparison of teachings and imposes no converse.
-/
namespace Talmud.DivinationImplications
open Catalog

def test (v : Person) (d h a : Prop) := v=«rabi» ∧ ((d → h) ∧ (¬d → a))

def attribution12 : List String := ["אמר", "רבי", "כל", "המנחש", "לו", "נחש", "שנאמר", "כי", "לא", "נחש", "ביעקב", "(במדבר", "כג,", "כג)", "והא", "בלמ\"ד", "אל\"ף", "כתיב", "אלא", "משום", "מידה", "כנגד", "מידה"]
def attribution13 : List String := ["תני", "אהבה", "בריה", "דרבי", "זירא", "כל", "אדם", "שאינו", "מנחש", "מכניסין", "אותו", "במחיצה", "שאפילו", "מלאכי", "השרת", "אין", "יכולין", "ליכנס", "בתוכה", "שנאמר", "כי", "לא", "נחש", "ביעקב", "ולא", "קסם", "בישראל", "וגו'", "(במדבר", "כג,", "כג)"]

def participant (p : Person) : Bool :=
  if p = «jacob» then decide ((attribution12.drop 10).take 1 = ["ביעקב"]) else
  if p = «ahava-b-rabbi-zeira» then decide ((attribution13.drop 1).take 4 = ["אהבה", "בריה", "דרבי", "זירא"]) else
  if p = «rav-zera» then decide ((attribution13.drop 3).take 2 = ["דרבי", "זירא"]) else
  false

theorem criterion (d h a : Prop) (q : test «rabi» d h a) :
    (participant «jacob» = true ∧
     participant «ahava-b-rabbi-zeira» = true ∧
     participant «rav-zera» = true) ∧
    (h ∨ a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (d h a : Prop) (q : test «rabi» d h a) :
    (participant «jacob» = true ∧
     participant «ahava-b-rabbi-zeira» = true ∧
     participant «rav-zera» = true) ∧
    (test «rabi» (¬d) h a ↔ h ∧ a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.DivinationImplications

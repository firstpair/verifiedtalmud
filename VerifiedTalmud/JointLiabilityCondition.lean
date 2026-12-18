import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 66b:8-10. Rabbi Yoshiah requires matched eligibility while Rabbi Yonatan cites a case of independent liability.
MODEL: Compare only the disputed matching condition with all other prerequisites fixed. The two flags describe each party’s independent eligibility.
-/
namespace Talmud.JointLiabilityCondition
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yoshiah» ∧ a ∧ b ∨ v=«rabbi-yonatan» ∧ a

def attribution8 : List String := ["והכתיב", "(דברים", "כב,", "כב)", "ומתו", "גם", "שניהם", "עד", "שיהו", "שניהן", "שוין", "שתיק", "רב"]
def attribution9 : List String := ["אמר", "שמואל", "מאי", "טעמא", "שתיק", "רב", "ונימא", "ליה", "(דברים", "כב,", "כה)", "ומת", "האיש", "אשר", "שכב", "עמה", "לבדו"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution8.drop 11).take 2 = ["שתיק", "רב"]) else
  if p = «shmuel-(amora)» then decide ((attribution9.drop 1).take 1 = ["שמואל"]) else
  false

theorem criterion (a b : Prop) :
    (participant «rav» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (test «rabbi-yonatan» a b ∧ ¬test «rabbi-yoshiah» a b ↔ a ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

theorem boundary (a b : Prop) :
    (participant «rav» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (test «rabbi-yoshiah» a b ↔ test «rabbi-yonatan» a b ∧ test «rabbi-yonatan» b a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

end Talmud.JointLiabilityCondition

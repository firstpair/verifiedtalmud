import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 53b:13-16. The clarification restricts the dispute about returning for a blessing to forgetfulness.
MODEL: For an otherwise obligated diner compare the strict return rule with permission to bless elsewhere after forgetting. The amoraic report has alternative attributions. Let d count remaining distance to the original place.
-/
namespace Talmud.ForgottenBlessingReturn
open Catalog

def test (s f : Prop) (d : Nat) := (¬s ∧ f) ∨ d=0

def attribution13 : List String := ["מי", "שאכל", "וכו':", "אמר", "רב", "זביד", "ואיתימא", "רב", "דימי", "בר", "אבא", "מחלוקת", "בשכח", "אבל", "במזיד", "ד\"ה", "יחזור", "למקומו", "ויברך"]

def participant (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((attribution13.drop 4).take 2 = ["רב", "זביד"]) else
  if p = «rav-dimi-b-abba» then decide ((attribution13.drop 7).take 4 = ["רב", "דימי", "בר", "אבא"]) else
  false

theorem criterion (f : Prop) (d : Nat) :
    (participant «rav-zevid» = true ∧
     participant «rav-dimi-b-abba» = true) ∧
    (test False f d ∧ ¬test True f d ↔ f ∧ 0<d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s f : Prop) (d k : Nat) (h : ¬test s f d) :
    (participant «rav-zevid» = true ∧
     participant «rav-dimi-b-abba» = true) ∧
    (test s f (d-k) ↔ d≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ForgottenBlessingReturn

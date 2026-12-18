import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 75b:7. Rabbi Shimon describes a loss exceeding the lender’s gain.
MODEL: Use comparable natural units only to analyze the inequality, not to assign a price to punishment or desecration.
-/
namespace Talmud.InterestNetLoss
open Catalog

def test (v : Person) (g l : Nat) := v=«shimon-bar-yochai» ∧ (g<l)

def attribution7 : List String := ["תניא", "ר\"ש", "אומר", "מלוי", "רבית", "יותר", "ממה", "שמרויחים", "מפסידים", "ולא", "עוד", "אלא", "שמשימים", "משה", "רבינו", "חכם", "ותורתו", "אמת", "ואומרין", "אילו", "היה", "יודע", "משה", "רבינו", "שיהיה", "ריוח", "בדבר", "לא", "היה", "כותבו"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution7.drop 19).take 5 = ["אילו", "היה", "יודע", "משה", "רבינו"]) else
  false

theorem criterion (g l h k : Nat) (q : test «shimon-bar-yochai» g l) (p : test «shimon-bar-yochai» h k) :
    (participant «moses» = true) ∧
    (test «shimon-bar-yochai» (g+h) (l+k) ∧ (l+k)-(g+h)≥2) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (g l r : Nat) :
    (participant «moses» = true) ∧
    (¬test «shimon-bar-yochai» (g+r) l ↔ l-g≤r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.InterestNetLoss

import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 11b:14. Rabbah bar Shmuel reports agreement with Rabbi Meir at ten handbreadths of upright support.
MODEL: Read ten as the minimum for agreement within the arched gateways under discussion. Hold other dimensions fixed.
-/
namespace Talmud.ArchSupportAgreement
open Catalog

def test (v w : Person) (r : Prop) (n : Nat) := v=«rabbah-bar-shmuel» ∧ w=«rabbi-meir» ∧ (r ∨ 10≤n)

def attribution14 : List String := ["אשכחיה", "רב", "ששת", "לרבה", "בר", "שמואל", "אמר", "ליה", "תני", "מר", "מידי", "בצורת", "הפתח", "א\"ל", "אין", "תנינא", "כיפה", "ר\"מ", "מחייב", "במזוזה", "וחכמים", "פוטרין", "ושוין", "שאם", "יש", "ברגליה", "עשרה", "שהיא", "חייבת"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((attribution14.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem criterion (n k : Nat) :
    (participant «rav-sheshet» = true) ∧
    (test «rabbah-bar-shmuel» «rabbi-meir» True n ∧ ¬test «rabbah-bar-shmuel» «rabbi-meir» False n ∧ test «rabbah-bar-shmuel» «rabbi-meir» False (n+k) ↔ n<10 ∧ 10-n≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbah-bar-shmuel»,«rabbi-meir»] at * <;> grind

theorem boundary (n : Nat) :
    (participant «rav-sheshet» = true) ∧
    (test «rabbah-bar-shmuel» «rabbi-meir» False n ∧ ¬test «rabbah-bar-shmuel» «rabbi-meir» False (n-1) ↔ n=10) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbah-bar-shmuel»,«rabbi-meir»] at * <;> grind

end Talmud.ArchSupportAgreement

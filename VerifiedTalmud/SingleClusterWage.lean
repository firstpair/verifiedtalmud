import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 111b:16-17. Rabbi Yose son of Rabbi Yehuda’s reading is explained through the case of even one cluster.
MODEL: For completed hired harvesting contrast the proposed single-cluster coverage with an additional minimum size. Hold nonpayment past the applicable deadline fixed.
-/
namespace Talmud.SingleClusterWage
open Catalog

def test (v : Person) (m n : Nat) := v=«rabbi-yose-b-yehudah» ∧ (0<n ∧ m≤n)

def attribution16 : List String := ["ורבי", "יוסי", "ברבי", "יהודה", "האי", "לא", "תלין", "פעולת", "שכיר", "אתך", "עד", "בקר", "מאי", "עביד", "ליה", "מיבעיא", "ליה", "לכדרב", "אסי", "דאמר", "רב", "אסי", "אפילו", "לא", "שכרו", "אלא", "לבצור", "לו", "אשכול", "אחד", "של", "ענבים", "עובר", "משום", "בל", "תלין"]

def participant (p : Person) : Bool :=
  if p = «rav-asi-single-cluster» then decide ((attribution16.drop 20).take 2 = ["רב", "אסי"]) else
  false

theorem criterion (m n : Nat) :
    (participant «rav-asi-single-cluster» = true) ∧
    (test «rabbi-yose-b-yehudah» 1 n ∧ ¬test «rabbi-yose-b-yehudah» m n ↔ 0<n ∧ n<m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (m : Nat) (q : test «rabbi-yose-b-yehudah» m 1) (n : Nat) :
    (participant «rav-asi-single-cluster» = true) ∧
    (test «rabbi-yose-b-yehudah» m n ↔ 0<n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SingleClusterWage

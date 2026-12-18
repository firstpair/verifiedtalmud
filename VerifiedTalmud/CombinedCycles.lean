import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 10b:11-13. Rabbi Elazar proposes joining pregnancy and nursing intervals. The baraita includes two plus one and equal halves of three cycles.
MODEL: Count nonoverlapping half cycles for the threshold only.
-/
namespace Talmud.CombinedCycles
open Catalog

def test (v : Person) (pregnancy nursing : Nat) := v=«rabbi-elazar-b-pedat» ∧ 6≤pregnancy+nursing

def attribution11 : List String := ["רבי", "יוסי", "אומר", "מעוברת", "וכו'", "תני", "תנא", "קמיה", "דר'", "אלעזר", "רבי", "יוסי", "אומר", "מעוברת", "ומניקה", "שעברו", "עליה", "ג'", "עונות", "דיה", "שעתה", "א\"ל", "פתחת", "בתרי", "וסיימת", "בחדא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution11.drop 10).take 5 = ["רבי", "יוסי", "אומר", "מעוברת", "ומניקה"]) else
  false

theorem mix (a b : Nat) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((test «rabbi-elazar-b-pedat» a b ∧ b<6) ↔ 6-a≤b ∧ b<6) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem equal (n : Nat) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    (test «rabbi-elazar-b-pedat» n n ↔ 3≤n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.CombinedCycles

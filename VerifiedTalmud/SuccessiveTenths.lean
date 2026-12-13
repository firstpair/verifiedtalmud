import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:4:7. The account of Rabbi Yoḥanan takes a tenth and a further tenth of what remains.
MODEL: Use exact shares on divisible quantities and distinguish the remainder from two tenths of the whole.
-/
namespace Talmud.SuccessiveTenths
open Catalog

def test (v : Person) (total first second rest : Nat) := v=«rabbi-yochanan-b-napacha» ∧ total=10*first ∧ total-first=10*second ∧ rest+first+second=total

theorem criterion (t f s a : Nat) (h : test «rabbi-yochanan-b-napacha» t f s a) :
    100*(f+s)=19*t ∧ 100*a=81*t := by
  simp [test] at * <;> grind

theorem boundary (t f s r : Nat) (h : test «rabbi-yochanan-b-napacha» t f s r) :
    100*(2*f-(f+s))=t ∧ (s=f ↔ t=0) := by
  simp [test] at * <;> grind

end Talmud.SuccessiveTenths

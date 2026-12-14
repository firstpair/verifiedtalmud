import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:1:26. Rabbi Hiyya’s monetary chain is recovered in stages from the Mishnah.
MODEL: Take exact counts for sela, denar, maah, pundion, issar and perutah in that order. No market variation is assumed.
-/
namespace Talmud.DenarToPerutahChain
open Catalog

def test (v : Person) (s d m p i x : Nat) := v=«rabbi-chiyya» ∧ (d=4*s ∧ m=6*d ∧ p=2*m ∧ i=2*p ∧ x=8*i)

theorem criterion (s d m p i x : Nat) (h : test «rabbi-chiyya» s d m p i x) :
    x=768*s ∧ x=192*d := by
  simp [test] at * <;> grind

theorem boundary (s d m p i x : Nat) (h : test «rabbi-chiyya» s d m p i x) :
    6*(32*(4*s))=x ∧ 4*s=d := by
  simp [test] at * <;> grind

end Talmud.DenarToPerutahChain

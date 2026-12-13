import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:5:8. Competing accounts of a single liability for a compound act.
MODEL: the two named classifications each count once. Their common
alternative counts twice. Compare independent cases without merging.
-/
namespace Talmud.LiabilityLabels
open Catalog

def account (authority : Person) (cases ignition cooking : Nat) :=
  (authority = «rabbi-yehudah-b-ilai» ∧ ignition=cases ∧ cooking=0) ∨
  (authority = «rabbi-yose-b-chalafta» ∧ ignition=0 ∧ cooking=cases)

theorem totals (n i j k l : Nat)
    (a : account «rabbi-yehudah-b-ilai» n i j)
    (b : account «rabbi-yose-b-chalafta» n k l) :
    i+j=k+l ∧ (i=k ↔ n=0) ∧ 2*n-(i+j)=n := by
  simp [account,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at *
  omega

theorem noRecovery (n : Nat) (h : 0<n) :
    ¬∃ f : Nat → Nat, ∀ v i c, account v n i c → f (i+c) = c := by
  rintro ⟨f,r⟩
  have a := r «rabbi-yehudah-b-ilai» n 0 (Or.inl ⟨rfl,rfl,rfl⟩)
  have b := r «rabbi-yose-b-chalafta» 0 n (Or.inr ⟨rfl,rfl,rfl⟩)
  simp at a b
  omega

end Talmud.LiabilityLabels

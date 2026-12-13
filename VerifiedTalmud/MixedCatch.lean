import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 39a:2. Nahman bar Abba cites Rav on mixed catches of sultanit. The following baraita permits a fish whose scales are yet to grow.
MODEL: Count a nonempty catch consisting of that type and prohibited companions only. Test intrinsic eligibility separately from the risk of admixture. No biological claims.
-/
namespace Talmud.MixedCatch
open Catalog

def intrinsicallyEligible (now future : Prop) := now ∨ future

def objection (v : Person) (target total : Nat) :=
  v = «rav-nachman-b-abba» ∧ target < total

theorem distinctLevels (n x : Nat) :
    (intrinsicallyEligible False True ∧ objection «rav-nachman-b-abba» n (n+x)) ↔
    0 < x := by
  simp [intrinsicallyEligible, objection]

theorem merge (n m a b : Nat) (h : n ≤ a) (k : m ≤ b) :
    objection «rav-nachman-b-abba» (n+m) (a+b) ↔
    objection «rav-nachman-b-abba» n a ∨ objection «rav-nachman-b-abba» m b := by
  simp [objection]
  omega

theorem underdetermined (n : Nat) (h : 0 < n) :
    (∃ a, n ≤ a ∧ ¬ objection «rav-nachman-b-abba» n a) ∧
    (∃ b, n ≤ b ∧ objection «rav-nachman-b-abba» n b) := by
  exact ⟨⟨n,Nat.le_refl n,by simp [objection]⟩,⟨n+n,by omega,by simp [objection,h]⟩⟩

end Talmud.MixedCatch

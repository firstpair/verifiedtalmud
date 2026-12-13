import VerifiedTalmud.Catalog
/-! Pesachim 108b:2–6. SOURCE: Rav Nahman bar Yitzhak's majority
condition and Shmuel's "each and every one". MODEL: nonnegative
integral ticks of a common size. In the dilution calculation only,
assume a cup is one quarter-log with one part wine to three of water.
No claim about the minimum sip in cups of different sizes. -/
namespace Talmud.WineMeasures
open Catalog
def share (p : Person) (cup own : Nat) :=
  p = «rav-nahman-b-yitzhak» ∧ own ≤ cup ∧ cup < 2*own

theorem least (v n : Nat) :
    share «rav-nahman-b-yitzhak» v n ↔ v/2+1 ≤ n ∧ n ≤ v := by
  simp [share]; omega

theorem gift (n m : Nat) :
    share «rav-nahman-b-yitzhak» (n+m) n ↔ m < n := by
  simp [share]; omega

theorem exclusive (v n m : Nat)
    (h : share «rav-nahman-b-yitzhak» v n) (k : share «rav-nahman-b-yitzhak» v m) :
    v < n+m := by
  simp [share] at h k; omega

def each (p : Person) (v a b c d : Nat) :=
  share p v a ∧ share p v b ∧ share p v c ∧ share p v d

theorem aggregate (v a b c d : Nat)
    (h : each «rav-nahman-b-yitzhak» v a b c d) :
    4*(v/2+1) ≤ a+b+c+d ∧ 2*v < a+b+c+d := by
  simp [each,least] at h; omega

theorem insufficient (v : Nat) (hv : 0 < v) :
    2*v < v+v+v+0 ∧ ¬ each «rav-nahman-b-yitzhak» v v v v 0 := by
  simp [each,share]; omega

def strength (p : Person) (q a b c d : Nat) :=
  p = «shmuel-(amora)» ∧ q ≤ 4*a ∧ q ≤ 4*b ∧ q ≤ 4*c ∧ q ≤ 4*d

theorem combined (q a b c d : Nat) (h : strength «shmuel-(amora)» q a b c d) :
    q ≤ a+b+c+d := by
  simp [strength] at h; omega

theorem tight (q a b c d : Nat) (h : a+b+c+d = q) :
    strength «shmuel-(amora)» q a b c d ↔ a = b ∧ b = c ∧ c = d := by
  simp [strength]; omega

theorem realizable (q : Nat) :
    (∃ a b c d, strength «shmuel-(amora)» q a b c d ∧ a+b+c+d = q) ↔ q%4 = 0 := by
  constructor
  · rintro ⟨a,b,c,d,h,e⟩
    rw [tight _ _ _ _ _ e] at h
    omega
  · intro h
    exact ⟨q/4,q/4,q/4,q/4,by simp [strength]; omega⟩

theorem rounding (q : Nat) :
    ∃ a, strength «shmuel-(amora)» q a a a a ∧ 4*a < q+4 ∧
      ∀ b c d e, strength «shmuel-(amora)» q b c d e → 4*a ≤ b+c+d+e := by
  refine ⟨(q+3)/4,by simp [strength]; omega,by omega,?_⟩
  intro b c d e h
  simp [strength] at h; omega
end Talmud.WineMeasures

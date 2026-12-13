import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 10b:14. Ketia bar Shalom leaves his property to Akiva and his colleagues. Akiva analogizes to the share of Aaron and the group of sons.
MODEL: Model only equal halves for named recipient and group. Equal internal distribution is an additional assumption tested separately.
-/
namespace Talmud.KetiaBequest
open Catalog

def halves (donor named : Person) (estate person group : Nat) :=
  donor = «ketiya-b-shalom» ∧ named = «rabbi-akiva» ∧ person + group = estate ∧ person = group

theorem exact (n : Nat) :
    (∃ p g, halves «ketiya-b-shalom» «rabbi-akiva» n p g) ↔ n%2 = 0 := by
  simp only [halves,eq_self,true_and]
  constructor
  · rintro ⟨p,g,h⟩
    omega
  · exact fun h => ⟨n/2,n/2,by omega⟩

theorem unique (n a b x y : Nat)
    (h : halves «ketiya-b-shalom» «rabbi-akiva» n a b)
    (k : halves «ketiya-b-shalom» «rabbi-akiva» n x y) : a = x ∧ b = y := by
  unfold halves at *
  omega

theorem perCapita (n each count : Nat) (positive : 0 < each)
    (h : halves «ketiya-b-shalom» «rabbi-akiva» n each (count * each)) : count = 1 := by
  have eq : count * each = 1 * each := by simpa using h.2.2.2.symm
  exact Nat.eq_of_mul_eq_mul_right positive eq

theorem threeRecipients (n : Nat) :
    halves «ketiya-b-shalom» «rabbi-akiva» (4*n) (2*n) (n+n) := by
  simp [halves]
  omega

end Talmud.KetiaBequest

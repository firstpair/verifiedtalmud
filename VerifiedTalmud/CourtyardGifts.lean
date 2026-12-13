import VerifiedTalmud.Catalog

namespace Talmud.CourtyardGifts
open Catalog

/- SOURCE: Jerusalem Shabbat 16:7:2.
MODELING: Account only for Yose ben Simai’s reported gifts after
the Sabbath. Use four denarii to one sela and count the leader’s
fifty separately. No claim of a duty to pay. -/

def account (giver : Person) (recipients total : Nat) :=
  giver = «yose-b-simai» ∧ total = 4*recipients + 50

theorem reconstruct (total : Nat) :
    (∃ n, account «yose-b-simai» n total) ↔ total ≥ 50 ∧ total % 4 = 2 := by
  constructor
  · rintro ⟨n,_,h⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨(total-50)/4,rfl,by omega⟩

theorem identify (m n t : Nat)
    (hm : account «yose-b-simai» m t) (hn : account «yose-b-simai» n t) : m = n := by
  unfold account at *
  omega

theorem groupExceeds (n t : Nat) (h : account «yose-b-simai» n t) :
    t - 50 > 50 ↔ 13 ≤ n := by
  unfold account at h
  omega

theorem budget (n t budget : Nat) (h : account «yose-b-simai» n t) :
    (t ≤ budget ∧ ¬ ∃ more, n < more ∧ ∃ cost,
      account «yose-b-simai» more cost ∧ cost ≤ budget) ↔
      t ≤ budget ∧ budget < t+4 := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    have e := h.2
    exact Nat.lt_of_not_ge (fun g =>
      b ⟨n+1,by omega,t+4,⟨rfl,by omega⟩,g⟩)
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    rintro ⟨m,k,c,p,r⟩
    unfold account at *
    omega

end Talmud.CourtyardGifts

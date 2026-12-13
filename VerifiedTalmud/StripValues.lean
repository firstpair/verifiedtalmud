import VerifiedTalmud.Catalog

namespace Talmud.StripValues
open Catalog

/- SOURCE: Jerusalem Yoma 4:2:2. The first report gives three
values, the second addresses only the cow's strip. Compare
Jerusalem Shekalim 4:2:2, which brackets זוז after זין. Yoma
itself reads זין. No equation of those terms is presumed.

MODELING: use the accounting convention of four zuz per sela
and two per shekel. Count values only. To compare complete
orders assume that the unmentioned entries stay unchanged,
and isolate what can be proved without that assumption. -/
structure Values where
  goat : Nat
  skin : Nat
  cow : Nat

def quote (p : Person) (v : Values) :=
  (p = «rabbi-yonatan» ∧ v.goat = 4 ∧ v.skin = 2 ∧ v.cow = 8) ∨
  (p = «shimon-b-chalafta» ∧ v.cow = 10)

def cost (v : Values) (g s c : Nat) := g * v.goat + s * v.skin + c * v.cow

theorem cow_only (a b : Values) (n : Nat)
    (x : quote «rabbi-yonatan» a) (y : quote «shimon-b-chalafta» b) :
    4 * cost b 0 0 n = 5 * cost a 0 0 n := by
  have ne : «rabbi-yonatan» ≠ «shimon-b-chalafta» := by decide
  simp [quote,ne,Ne.symm ne] at x y
  simp [cost,x.2.2,y]
  omega

theorem completion_test (a b : Values)
    (x : quote «rabbi-yonatan» a) (y : quote «shimon-b-chalafta» b) :
    (∀ g s c, cost b g s c = cost a g s c + 2*c) ↔
      b.goat = a.goat ∧ b.skin = a.skin := by
  constructor
  · intro h
    exact ⟨by simpa [cost] using h 1 0 0,by simpa [cost] using h 0 1 0⟩
  · intro h g s c
    have ne : «rabbi-yonatan» ≠ «shimon-b-chalafta» := by decide
    simp [quote,ne,Ne.symm ne] at x y
    simp [cost,h.1,h.2,x.2.2,y]
    omega

theorem reversed_total :
    ∃ a b, quote «rabbi-yonatan» a ∧ quote «shimon-b-chalafta» b ∧
      a.cow < b.cow ∧ cost b 1 1 1 < cost a 1 1 1 := by
  refine ⟨⟨4,2,8⟩,⟨1,1,10⟩,?_⟩
  simp [quote,cost]

theorem disputed_budget (a b : Values) (g s c budget : Nat)
    (x : quote «rabbi-yonatan» a) (y : quote «shimon-b-chalafta» b)
    (same : b.goat = a.goat ∧ b.skin = a.skin) :
    (cost a g s c ≤ budget ∧ budget < cost b g s c) ↔
      cost a g s c ≤ budget ∧ budget - cost a g s c < 2*c := by
  rw [(completion_test a b x y).mpr same]
  omega

/-- Double the amount to express two and a half sela exactly. -/
theorem ten_units (sela unit : Nat) :
    2 * (10 * unit) = 5 * sela ↔ sela = 4 * unit := by
  omega

end Talmud.StripValues

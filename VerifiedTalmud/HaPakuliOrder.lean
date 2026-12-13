import VerifiedTalmud.Catalog

namespace Talmud.HaPakuliOrder
open Catalog

/- SOURCE: Megillah 17b:8–10.
MODELING: Encode the fixed order by strictly increasing positions for eighteen blessings, numbered from zero. The separate report about the 120 elders is not assigned exclusively to Yoḥanan. -/

def order (who beforeWhom : Person) (pos : Nat → Nat) :=
  who = «shimon-hapaqoli» ∧ beforeWhom = «rabban-gamliel» ∧
  (∀ i, i < 18 → pos i < 18) ∧ (∀ i, i < 17 → pos i < pos (i+1))

theorem lower {p} (h : order «shimon-hapaqoli» «rabban-gamliel» p) (i : Nat)
    (hi : i < 18) : i ≤ p i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := h.2.2.2 i (by omega)
    specialize ih (by omega)
    omega

theorem exactPosition {p} (h : order «shimon-hapaqoli» «rabban-gamliel» p) (i : Nat)
    (hi : i < 18) : p i = i := by
  have shift : ∀ k, i+k < 18 → p i + k ≤ p (i+k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have step := h.2.2.2 (i+k) (by omega)
      specialize ih (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      omega
  have lo := lower h i hi
  have top := h.2.2.1 (i+(17-i)) (by omega)
  specialize shift (17-i) (by omega)
  omega

theorem opening {p} (h : order «shimon-hapaqoli» «rabban-gamliel» p) :
    p 3 = p 2 + 1 ∧ p 4 = p 3 + 1 := by
  rw [exactPosition h 2 (by decide),exactPosition h 3 (by decide),exactPosition h 4 (by decide)]
  decide

end Talmud.HaPakuliOrder

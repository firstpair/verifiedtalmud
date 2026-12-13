import VerifiedTalmud.Catalog

namespace Talmud.PresumedStock
open Catalog

/- SOURCE: Jerusalem Gittin 3:8:1–2. Produce or funds set
aside for future use are later found missing. Rabbi Elazar b.
Antigonos in the name of Rabbi Elazar b. Yannai casts doubt
only on the last day. Rabbi Yohanan protects only the first.

MODELING: compare an interval of n ticks, numbered from zero,
from confirmation to discovery. One day is d ticks. Restrict
to at least one whole day to avoid short-interval conventions.
"Protected" means outside this particular doubt, not certainty
about when the stock disappeared. -/
def protectedLength (teacher : Person) (n d : Nat) :=
  if teacher = «rabbi-yochanan-b-napacha» then d else n-d

def protectedAt (teacher : Person) (n d i : Nat) :=
  (teacher = «rabbi-yochanan-b-napacha» ∨ teacher = «rebbi-eleazar-b-rebbi-yannai») ∧
  i < n ∧ i < protectedLength teacher n d

theorem exact_window (d n i : Nat) (h : d ≤ n) :
    (protectedAt «rebbi-eleazar-b-rebbi-yannai» n d i ↔ i+d < n) ∧
    (protectedAt «rabbi-yochanan-b-napacha» n d i ↔ i < d) := by
  have ne : «rebbi-eleazar-b-rebbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [protectedAt,protectedLength,ne]
  omega

theorem agreement (d n : Nat) (h : d ≤ n) :
    (∀ i, protectedAt «rebbi-eleazar-b-rebbi-yannai» n d i ↔
      protectedAt «rabbi-yochanan-b-napacha» n d i) ↔ n = 2*d := by
  constructor
  · intro same
    have a := same d
    have b := same (n-d)
    rw [(exact_window _ _ _ h).1,(exact_window _ _ _ h).2] at a b
    omega
  · intro eq i
    rw [(exact_window _ _ _ h).1,(exact_window _ _ _ h).2]
    omega

theorem longer_span (d n i : Nat) (h : 2*d ≤ n) :
    (protectedAt «rebbi-eleazar-b-rebbi-yannai» n d i ∧
      ¬ protectedAt «rabbi-yochanan-b-napacha» n d i) ↔
    d ≤ i ∧ i < n-d := by
  have e := exact_window d n i (by omega)
  rw [e.1,e.2]
  omega

theorem shorter_span (d n i : Nat) (lo : d ≤ n) (_hi : n ≤ 2*d) :
    (protectedAt «rabbi-yochanan-b-napacha» n d i ∧
      ¬ protectedAt «rebbi-eleazar-b-rebbi-yannai» n d i) ↔
    n-d ≤ i ∧ i < d := by
  rw [(exact_window _ _ _ lo).1,(exact_window _ _ _ lo).2]
  omega

theorem marginal_tick (d n i : Nat) (h : d ≤ n) :
    (protectedAt «rebbi-eleazar-b-rebbi-yannai» (n+1) d i ∧
      ¬ protectedAt «rebbi-eleazar-b-rebbi-yannai» n d i ↔ i = n-d) ∧
    (protectedAt «rabbi-yochanan-b-napacha» (n+1) d i ↔
      protectedAt «rabbi-yochanan-b-napacha» n d i) := by
  have a := exact_window d n i h
  have b := exact_window d (n+1) i (by omega)
  rw [a.1,a.2,b.1,b.2]
  omega

theorem strict_difference (d n : Nat) (h : d ≤ n) :
    (∃ i, protectedAt «rebbi-eleazar-b-rebbi-yannai» n d i ∧
      ¬ protectedAt «rabbi-yochanan-b-napacha» n d i) ↔ 2*d < n := by
  constructor
  · rintro ⟨i,a,b⟩
    rw [(exact_window _ _ _ h).1] at a
    rw [(exact_window _ _ _ h).2] at b
    omega
  · intro k
    exact ⟨d,(longer_span _ _ _ (by omega)).mpr ⟨Nat.le_refl _,by omega⟩⟩

end Talmud.PresumedStock

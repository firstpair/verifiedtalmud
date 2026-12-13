import VerifiedTalmud.Catalog

namespace Talmud.SpacingArgument
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 1:9:1–2.
MODELING: Formalize the glass example and the response about withdrawal as a test of whether a common rule depending only on clearance can describe both. Do not turn the example into a physical law. -/

def glass (p : Person) (inward outward : Nat → Prop) :=
  p = «rebbi-abba-b-rebbi-mamal» ∧ inward 0 ∧ outward 0

def roof (inward outward : Nat → Prop) := inward 0 ∧ ¬ outward 0

theorem insertionOnly (i o j q : Nat → Prop)
    (g : glass «rebbi-abba-b-rebbi-mamal» i o) (r : roof j q) :
    (i 0 ↔ j 0) ∧ ¬ ∃ test : Prop → Prop, (test (i 0) ↔ o 0) ∧ (test (j 0) ↔ q 0) := by
  have e : i 0 ↔ j 0 := ⟨fun _ => r.1,fun _ => g.2.1⟩
  refine ⟨e,?_⟩
  rintro ⟨test,a,b⟩
  have h := a.mpr g.2.2
  rw [propext e] at h
  exact r.2 (b.mp h)

theorem equalWidth (i o j q : Nat → Prop)
    (g : glass «rebbi-abba-b-rebbi-mamal» i o) (r : roof j q) :
    ¬ ∃ rule : Nat → Prop, (∀ n, rule n ↔ o n) ∧ (∀ n, rule n ↔ q n) := by
  rintro ⟨rule,a,b⟩
  exact r.2 ((b 0).mp ((a 0).mpr g.2.2))

theorem compatible :
    ∃ i o j q : Nat → Prop, glass «rebbi-abba-b-rebbi-mamal» i o ∧ roof j q ∧
      (∀ n, i n ↔ j n) ∧ (∀ n, 0 < n → (o n ↔ q n)) := by
  exact ⟨fun _ => True,fun _ => True,fun _ => True,fun n => 0 < n,
    ⟨rfl,trivial,trivial⟩,⟨trivial,Nat.lt_irrefl _⟩,fun _ => Iff.rfl,
    fun _ h => ⟨fun _ => h,fun _ => trivial⟩⟩

end Talmud.SpacingArgument

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim  1:4:1,5. Compare the maternal qualification and Judah's appeal
to Abraham as father of all peoples.
MODEL: each subject already brings fruit. The sole issue is entitlement
to say "our forefathers". The ancestry relation is interpretive.
-/
namespace Talmud.AncestorWords
open Catalog

variable {α : Type}

def universal (patriarch : Person) (kin : α → Prop) :=
  patriarch = «abraham» ∧ ∀ x, kin x

def declare (teacher : Person) (kin say : α → Prop) :=
  teacher = «rabbi-yehudah-b-ilai» ∧ ∀ x, say x ↔ kin x

theorem disagreement (kin say maternal : α → Prop)
    (h : universal «abraham» kin) (j : declare «rabbi-yehudah-b-ilai» kin say) :
    (∃ x, ¬(say x ↔ maternal x)) ↔ ¬∀ x, maternal x := by
  simp [j.2,h.2]

theorem uniquePractice (k l p q : α → Prop)
    (u : universal «abraham» k) (v : universal «abraham» l)
    (a : declare «rabbi-yehudah-b-ilai» k p)
    (b : declare «rabbi-yehudah-b-ilai» l q) : p = q := by
  funext x
  exact propext ((a.2 x).trans ((iff_of_true (u.2 x) (v.2 x)).trans (b.2 x).symm))

theorem oneCaseInsufficient (a b : α) (ne : a ≠ b) :
    ∃ kin say : α → Prop, declare «rabbi-yehudah-b-ilai» kin say ∧
      say a ∧ ¬say b ∧ ¬universal «abraham» kin := by
  exact ⟨(· = a), (· = a), ⟨rfl, fun _ => Iff.rfl⟩, rfl, Ne.symm ne,
    fun h => ne (h.2 b).symm⟩

end Talmud.AncestorWords

import VerifiedTalmud.Catalog

namespace Talmud.TestimonyGroups
open Catalog

/- SOURCE: Jerusalem Makkot 1:6:1–2. Two witnesses in each
group. If some see one another, their statements count as
one testimony, otherwise two. Rabbi Yirmeyah draws attention
to the restriction to two per group. The three-per-group case
is outside that rule.

MODELING: a link records the mutual visibility of one pair
drawn from different groups. No assumptions on individual
one-way sight. Compare counts of testimonies only. -/
abbrev Links := Bool → Bool → Prop

def joined (r : Links) := ∃ a b, r a b

noncomputable def count (r : Links) : Nat := by
  classical
  exact if joined r then 1 else 2

def transpose (r : Links) : Links := fun x y => r y x

theorem exchange (r : Links) :
    count (transpose r) = count r := by
  have eq : joined (transpose r) ↔ joined r := by
    constructor <;> rintro ⟨a,b,h⟩ <;> exact ⟨b,a,h⟩
  unfold count
  grind

theorem merge_criterion (r : Links) :
    count r = 1 ↔ ∃ a b, r a b := by
  classical
  change count r = 1 ↔ joined r
  unfold count
  split <;> simp_all

theorem monotone (r s : Links) (h : ∀ a b, r a b → s a b) :
    count s ≤ count r := by
  have imp : joined r → joined s := by
    rintro ⟨a,b,h₁⟩
    exact ⟨a,b,h a b h₁⟩
  unfold count
  grind

theorem union (r s : Links) :
    count (fun a b => r a b ∨ s a b) =
      min (count r) (count s) := by
  have h : joined (fun a b => r a b ∨ s a b) ↔
      joined r ∨ joined s := by
    simp [joined,exists_or]
  unfold count
  grind

theorem partial_suffices :
    ∃ r : Links, count r = 1 ∧
      (∃ a, ∀ b, ¬ r a b) ∧ (∃ b, ∀ a, ¬ r a b) := by
  refine ⟨fun a b => a = false ∧ b = false,(merge_criterion _).mpr ?_,?_,?_⟩
  · exact ⟨false,false,rfl,rfl⟩
  · exact ⟨true,by simp⟩
  · exact ⟨true,by simp⟩

/- The qualification limits the inference. A function on group
size and existence of a cross-group pair represents possible
extensions only. No answer for triples is ascribed to the text. -/
def extendsPairs (p : Person) (f : Nat → Prop → Nat) :=
  p = «rabbi-yirmeyah» ∧ ∀ r : Links, f 2 (∃ a b, r a b) = count r

theorem triples_open (link : Prop) :
    ∃ f g, extendsPairs «rabbi-yirmeyah» f ∧ extendsPairs «rabbi-yirmeyah» g ∧
      f 3 link = 1 ∧ g 3 link = 2 := by
  classical
  refine ⟨fun n l => if n = 2 then (if l then 1 else 2) else 1,
    fun n l => if n = 2 then (if l then 1 else 2) else 2,?_,?_,by simp,by simp⟩
  all_goals simp [extendsPairs,count,joined]

end Talmud.TestimonyGroups

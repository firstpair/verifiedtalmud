import VerifiedTalmud.Catalog

namespace Talmud.SabbaticalTrade
open Catalog

/- SOURCE: Jerusalem Maasrot 5:3:10–11. The discussion qualifies
"from everyone" for flax, then floats a parallel qualification
for vetch. Keep the latter tentative. Distinguish a seller of
unknown status from one positively suspected. The Mishnah's
list of seeds is not itself a list of whole plants.

MODELING: test permission on the axis of seller status alone
in the two cases named. Do not equate unknown with trustworthy. -/
inductive Seller where | unknown | suspect
  deriving DecidableEq
open Seller

abbrev Policy := Seller → Prop

def flax (via teacher : Person) (f : Policy) :=
  via = «menahem-b-maximus-the-brother-of-jonathan-caiphas» ∧
  teacher = «rabbi-ammi» ∧ f unknown ∧ ¬ f suspect

def vetch (via teacher : Person) (qualified : Bool) (f : Policy) :=
  via = «zeugos-relative-of-abba-bar-zavda» ∧ teacher = «rabbi-abahu» ∧
  f unknown ∧ (f suspect ↔ qualified = false)

theorem no_literal_flax (f : Policy)
    (h : flax «menahem-b-maximus-the-brother-of-jonathan-caiphas» «rabbi-ammi» f) :
    ¬ (∀ s, f s) ∧ ¬ (∀ s, ¬ f s) := by
  exact ⟨fun a => h.2.2.2 (a suspect),fun a => a unknown h.2.2.1⟩

theorem difference (f g : Policy) (q : Bool) (s : Seller)
    (a : flax «menahem-b-maximus-the-brother-of-jonathan-caiphas» «rabbi-ammi» f)
    (b : vetch «zeugos-relative-of-abba-bar-zavda» «rabbi-abahu» q g) :
    (g s ∧ ¬ f s) ↔ s = suspect ∧ q = false := by
  have u := b.2.2.2
  cases s <;> simp [a.2.2.1,a.2.2.2,u]

theorem exact_parallel (f g : Policy) (q : Bool)
    (a : flax «menahem-b-maximus-the-brother-of-jonathan-caiphas» «rabbi-ammi» f)
    (b : vetch «zeugos-relative-of-abba-bar-zavda» «rabbi-abahu» q g) :
    (∀ s, f s ↔ g s) ↔ q = true := by
  constructor
  · intro same
    cases q
    · exact (a.2.2.2 ((same suspect).mpr (b.2.2.2.mpr rfl))).elim
    · rfl
  · rintro rfl s
    obtain ⟨_,_,gu,gs⟩ := b
    cases s <;> simp [a.2.2.1,a.2.2.2,gu,gs]

theorem unconditional_core (s : Seller) :
    (∀ q g, vetch «zeugos-relative-of-abba-bar-zavda» «rabbi-abahu» q g → g s) ↔
    s = unknown := by
  constructor
  · intro h
    exact h true (fun t => t = unknown) ⟨rfl,rfl,rfl,by simp⟩
  · rintro rfl _ _ h
    exact h.2.2.1

/- What force can the inference from the list of seeds have?
Model a strong reading excluding the whole commodity everywhere,
and a weaker reading denying a blanket permission. -/
def seedContrast (seeds crop : Policy) :=
  (∀ s, seeds s) ∧ ¬ (∀ s, crop s)

theorem seed_test (q : Bool) (g seeds : Policy)
    (a : vetch «zeugos-relative-of-abba-bar-zavda» «rabbi-abahu» q g)
    (listed : ∀ s, seeds s) :
    (seedContrast seeds g ↔ q = true) ∧ ¬ (∀ s, ¬ g s) := by
  have h : (∀ s, g s) ↔ g suspect := by
    exact ⟨fun f => f suspect,fun hs s => by cases s; exact a.2.2.1; exact hs⟩
  refine ⟨?_,fun k => k unknown a.2.2.1⟩
  have gs := a.2.2.2
  cases q <;> simp [seedContrast,listed,h,gs]

end Talmud.SabbaticalTrade

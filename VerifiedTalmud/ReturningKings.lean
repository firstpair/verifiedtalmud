import VerifiedTalmud.Catalog

/-!
Sanhedrin 90a:17 and Jerusalem Sanhedrin 10:2:1,14.
The lists record the exclusions in a particular text. A change to one entry
is a minimal reconstruction of the objection, not a judgment on anyone.
Sanhedrin 103a:2 uses Ahab's entire reign as a measure within Manasseh's.
-/
namespace Talmud.ReturningKings
open Catalog

def west := [«ahab», «yerovam-(son-of-nebat)», «menasseh-(king-of-judah)»]
def east := [«yerovam-(son-of-nebat)», «ahab», «menasseh-(king-of-judah)»]
def others := [«balaam», «doeg», «achitofel», «gechazi»]

theorem collation :
    west ++ others ≠ east ++ others ∧
    (west ++ others).Perm (east ++ others) := by
  exact ⟨by decide, List.Perm.swap _ _ _⟩

theorem seven :
    (east ++ others).Nodup ∧ east.length = 3 ∧ others.length = 4 ∧
    (west ++ others).Nodup := by decide

theorem commoners (p : Person) :
    (p ∈ west ++ others ∧ p ∉ east) ↔
    p = «balaam» ∨ p = «doeg» ∨ p = «achitofel» ∨ p = «gechazi» := by
  have disjoint := (List.nodup_append.mp seven.1).2.2
  rw [collation.2.mem_iff, List.mem_append]
  suffices (p ∈ east ∨ p ∈ others) ∧ p ∉ east ↔ p ∈ others by simpa [others] using this
  exact ⟨fun ⟨h,k⟩ => h.resolve_left k, fun h => ⟨.inr h, fun k => disjoint p k p h rfl⟩⟩

def excludes (critic p : Person) :=
  p ∈ west ++ others ∧ ¬(critic = «rabbi-yehudah-b-ilai» ∧ p = «menasseh-(king-of-judah)»)

theorem point_of_dispute (p : Person) :
    (p ∈ east ++ others ∧ ¬excludes «rabbi-yehudah-b-ilai» p) ↔
    p = «menasseh-(king-of-judah)» := by
  rw [← collation.2.mem_iff]
  constructor
  · rintro ⟨h,k⟩
    apply Classical.byContradiction
    intro e
    exact k ⟨h,fun a => e a.2⟩
  · rintro rfl
    exact ⟨by decide,fun h => h.2 ⟨rfl,rfl⟩⟩

theorem remaining_kings (p : Person) :
    (p ∈ east ∧ excludes «rabbi-yehudah-b-ilai» p) ↔
    p = «ahab» ∨ p = «yerovam-(son-of-nebat)» := by
  constructor
  · rintro ⟨h,_,k⟩
    simp [east] at h
    rcases h with rfl|rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
    · exact False.elim (k ⟨rfl,rfl⟩)
  · rintro (rfl|rfl) <;> unfold excludes <;> decide

structure Reading where
  restored : Person → Prop
  share : Person → Prop

def reply (r : Reading) := r.restored «menasseh-(king-of-judah)» ∧
  ¬r.share «menasseh-(king-of-judah)»

theorem no_general_inference (r : Reading) (h : reply r) :
    ¬∀ p, r.restored p → r.share p := fun rule => h.2 (rule _ h.1)

theorem same_verse :
    ∃ r s : Reading, r.restored = s.restored ∧ reply r ∧
    s.share «menasseh-(king-of-judah)» ∧
    ∀ p, p ≠ «menasseh-(king-of-judah)» → (r.share p ↔ s.share p) := by
  let m := «menasseh-(king-of-judah)»
  exact ⟨⟨(· = m), fun _ => False⟩, ⟨(· = m), (· = m)⟩,
    rfl, ⟨rfl,id⟩, rfl, fun _ h => ⟨False.elim,h⟩⟩

theorem open_door (accepted : Person → Prop)
    (answer : ¬accepted «menasseh-(king-of-judah)» → ∀ p, ¬accepted p) :
    (∃ p, accepted p) ↔ accepted «menasseh-(king-of-judah)» := by
  constructor
  · rintro ⟨p,h⟩
    exact Classical.byContradiction fun k => answer k p h
  · exact fun h => ⟨_,h⟩

def account (years : Person → Nat) (late : Nat) :=
  years «menasseh-(king-of-judah)» = years «ahab» + late

theorem division (years : Person → Nat) (late : Nat)
    (m : years «menasseh-(king-of-judah)» = 55)
    (a : years «ahab» = 22) :
    account years late ↔ late = 33 := by unfold account; omega

theorem longer_period (years : Person → Nat) (late : Nat) (h : account years late) :
    years «ahab» < late ↔ 2 * years «ahab» < years «menasseh-(king-of-judah)» := by
  unfold account at h
  omega

end Talmud.ReturningKings

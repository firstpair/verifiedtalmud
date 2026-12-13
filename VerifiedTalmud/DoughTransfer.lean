import VerifiedTalmud.Catalog

namespace Talmud.DoughTransfer
open Catalog

/- SOURCE: Jerusalem Challah 3:4:1,3,7. Transfer before or after
rolling, Judah's mixed workforces, and Jonah's objection to Kahana.
MODELING: In the transfer comparison use the plain crust reading of
Akiva only, before the later qualifications. The ownership changes
once, away from either test event. In the final argument the exemption
from rolling and that from finishing the grain heap are different
propositions. No identification among the several Kahanas. -/

def crust (speaker : Person) (gift baked : Nat) :=
  speaker = Person.akiva ∧ gift < baked

def rolled (gift roll : Nat) := gift < roll

theorem disagreement (gift roll baked : Nat) :
    (gift ≠ roll ∧ gift ≠ baked ∧ roll < baked ∧
      ¬ (crust Person.akiva gift baked ↔ rolled gift roll)) ↔
      roll < gift ∧ gift < baked := by
  simp only [crust,rolled,eq_self,true_and]
  omega

theorem separatingTransfer (roll baked : Nat) (order : roll < baked) :
    (∃ gift, gift ≠ roll ∧ crust Person.akiva gift baked ∧ ¬ rolled gift roll) ↔
      roll + 1 < baked := by
  simp only [crust,rolled,eq_self,true_and]
  constructor
  · rintro ⟨g,hn,h,h'⟩
    omega
  · intro h
    exact ⟨roll+1,by omega,h,by omega⟩

-- Only the two opposing ownership/workforce cases in Judah's report.
def mixedCrew (p : Person) (test : Bool → Bool → Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ test true false ∧ ¬ test false true

theorem ownerControls (t : Bool → Bool → Prop) (h : mixedCrew «rabbi-yehudah-b-ilai» t)
    (owner workers : Bool) (opp : owner ≠ workers) : t owner workers ↔ owner = true := by
  obtain ⟨_,a,b⟩ := h
  cases owner <;> cases workers <;> simp_all

theorem matchedTeamsOpen (a b : Prop) :
    ∃ test, mixedCrew «rabbi-yehudah-b-ilai» test ∧
      (test true true ↔ a) ∧ (test false false ↔ b) := by
  refine ⟨fun owner workers => if owner = workers then (if owner then a else b)
    else owner = true, ?_⟩
  simp [mixedCrew]

structure View where
  rollTemple : Prop
  heapTemple : Prop
  rollGentile : Prop
  heapGentile : Prop

def eleazar (interpreter tanna : Person) (v : View) :=
  interpreter = «rabbi-elazar-b-pedat» ∧ tanna = Person.akiva ∧ v.rollTemple

def kahana (tanna : Person) (v : View) := tanna = Person.akiva ∧ ¬ v.heapTemple

def parallel (p : Person) (v : View) :=
  p = «rabbi-yonah» ∧ (v.rollTemple ↔ v.heapTemple)

theorem jonahConflict (v : View)
    (link : parallel «rabbi-yonah» v) (a : eleazar «rabbi-elazar-b-pedat» Person.akiva v) :
    ¬ kahana Person.akiva v := by
  intro k
  exact k.2 (link.2.mp a.2.2)

theorem converseConflict (v : View)
    (k : kahana Person.akiva v) :
    parallel «rabbi-yonah» v ↔ ¬ v.rollTemple := by
  exact ⟨fun link h => k.2 (link.2.mp h),
    fun hn => ⟨rfl, fun h => (hn h).elim, fun h => (k.2 h).elim⟩⟩

-- Hanina uses the rabbis' asymmetry as a precedent. This is not a
-- claim that Akiva accepts their rule for dough under Gentile control.
def precedent (speaker : Person) (rabbis : View) :=
  speaker = «hanina-son-of-rabbi-hillel» ∧ rabbis.rollGentile ∧ ¬ rabbis.heapGentile

theorem analogyFails (r : View) (h : precedent «hanina-son-of-rabbi-hillel» r) :
    ¬ ((r.rollTemple → r.heapTemple) ∧ (r.rollGentile → r.heapGentile)) := by
  intro law
  exact h.2.2 (law.2 h.2.1)

theorem compatibility (r : View) (h : precedent «hanina-son-of-rabbi-hillel» r)
    (other : Prop) :
    ∃ v, eleazar «rabbi-elazar-b-pedat» Person.akiva v ∧ kahana Person.akiva v ∧
      ¬ v.rollGentile ∧ (v.heapGentile ↔ other) ∧
      (v.rollTemple ↔ r.rollGentile) ∧ (v.heapTemple ↔ r.heapGentile) := by
  exact ⟨⟨r.rollGentile,r.heapGentile,False,other⟩, ⟨rfl,rfl,h.2.1⟩, ⟨rfl,h.2.2⟩,
    id, Iff.rfl, Iff.rfl, Iff.rfl⟩

end Talmud.DoughTransfer

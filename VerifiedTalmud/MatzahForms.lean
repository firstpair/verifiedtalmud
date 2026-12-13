import VerifiedTalmud.Catalog

namespace Talmud.MatzahForms
open Catalog

/- SOURCE: Jerusalem Pesachim 2:4:12. Judah reports Boethus ben
Zenon's request to Rabban Gamliel and the sages. The answer changes
from delay to how a special exception would be understood.
MODELING: Suppose an observer can distinguish makers but sees only
a specified feature of the procedure. These are hypotheses about
information, not an assertion about observers or a baking standard.
The separate comparison with wafers is not used to override the reply. -/

variable {Method Seen : Type}

def proposal (speaker : Person) (allowed : Method → Prop) (hand mold : Method) :=
  speaker = «boetius-b-zenon» ∧ ¬ allowed hand ∧ allowed mold

def response (addressed : Person) (allowed : Method → Prop) (hand mold : Method) :=
  addressed = «rabban-gamliel» ∧ ¬ allowed hand ∧ ¬ allowed mold

def recognizable (see : Method → Seen) (p : Method → Prop) :=
  ∃ f : Seen → Prop, ∀ x, f (see x) ↔ p x

theorem information (see : Method → Seen) (p : Method → Prop) :
    recognizable see p ↔ ∀ x y, see x = see y → (p x ↔ p y) := by
  constructor
  · rintro ⟨f,h⟩ x y e
    rw [← h x,← h y,e]
  · intro h
    refine ⟨fun s => ∃ m, see m = s ∧ p m,fun x => ?_⟩
    exact ⟨by rintro ⟨m,e,hm⟩; exact (h m x e).mp hm,fun hx => ⟨x,rfl,hx⟩⟩

theorem exactObstacle (see : Method → Seen) (h m : Method) :
    (∃ p, recognizable see p ∧ proposal «boetius-b-zenon» p h m) ↔ see h ≠ see m := by
  constructor
  · rintro ⟨p,hp,_,no,yes⟩ eq
    exact no (((information see p).mp hp h m eq).mpr yes)
  · intro ne
    exact ⟨fun x => see x = see m,⟨fun s => s = see m,fun _ => Iff.rfl⟩,rfl,ne,rfl⟩

theorem uniformReply (see : Method → Seen) (p : Method → Prop) (h m : Method)
    (same : see h = see m) (known : recognizable see p) (initial : ¬ p h) :
    response «rabban-gamliel» p h m := by
  exact ⟨rfl,initial,fun yes => initial (((information _ _).mp known h m same).mpr yes)⟩

theorem makerConfound (h m : Method) (p : Method → Prop)
    (asked : proposal «boetius-b-zenon» p h m) :
    ∃ f : Person → Prop, (f «boetius-b-zenon» ↔ p m) ∧
      ∀ other, other ≠ «boetius-b-zenon» → (f other ↔ p h) := by
  refine ⟨fun who => who = «boetius-b-zenon»,?_,?_⟩
  · simp [asked.2.2]
  · intro other ne
    simp [ne,asked.2.1]

theorem speedAlone (h m : Method) (handTime moldTime bound : Nat)
    (shorter : moldTime < bound) (slower : bound ≤ handTime)
    (policy : Method → Prop) (first : policy h ↔ handTime < bound)
    (second : policy m ↔ moldTime < bound) :
    proposal «boetius-b-zenon» policy h m ∧ ¬ response «rabban-gamliel» policy h m := by
  have yes := second.mpr shorter
  exact ⟨⟨rfl,fun a => Nat.not_lt_of_ge slower (first.mp a),yes⟩,fun r => r.2.2 yes⟩

end Talmud.MatzahForms

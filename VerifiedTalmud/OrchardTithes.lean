import VerifiedTalmud.Catalog

namespace Talmud.OrchardTithes
open Catalog

/- SOURCE: Jerusalem Maasrot 1:3:1,3–5. Nehorai's apple tradition,
the asymmetric inference concerning an unripe etrog, and the separate
almond tradition of Ishmael in his father's name.
MODELING: For the etrog, take only the claims that are actually tested.
A compatible completion of a partial view is a logical countermodel,
not a new attribution. Small and unripe are identified only for the
etrog in the argument of paragraph 4. -/

def apple (via speaker : Person) (honey large : Prop) :=
  via = «nehorai-b-shania» ∧ speaker = «shimon-bar-yochai» ∧ (honey ∨ large)

theorem sizeMatters (h : Prop) :
    (¬ (apple «nehorai-b-shania» «shimon-bar-yochai» h True ↔
        apple «nehorai-b-shania» «shimon-bar-yochai» h False)) ↔ ¬ h := by
  simp [apple]

theorem agreementOnReading (included : Prop → Prop) :
    (∀ honey large : Prop, included honey →
      apple «nehorai-b-shania» «shimon-bar-yochai» honey large) ↔
    ∀ honey : Prop, included honey → honey := by
  simp only [apple, eq_self, true_and]
  exact ⟨fun h p hp => (h p False hp).resolve_right id, fun h p _ hp => Or.inl (h p hp)⟩

inductive Etrog where | unripe | spotted | molded | spherical deriving DecidableEq

structure Tests where
  ritual : Etrog → Prop
  tithe : Etrog → Prop

def exceptions (m : Tests) :=
  ∀ x, x ≠ Etrog.unripe → ¬ m.ritual x ∧ m.tithe x

def unfit (speaker : Person) (m : Tests) :=
  speaker = Person.akiva ∧ ¬ m.ritual .unripe

def exempt (speaker : Person) (m : Tests) :=
  speaker = «shimon-bar-yochai» ∧ ¬ m.tithe .unripe

theorem noEquivalence (m : Tests) (h : exceptions m) :
    ¬ (∀ x, m.tithe x → m.ritual x) := by
  obtain ⟨hr,ht⟩ := h .spotted (by decide)
  exact fun k => hr (k .spotted ht)

theorem oneDirection (m : Tests) (h : exempt «shimon-bar-yochai» m)
    (bridge : ∀ x, m.ritual x → m.tithe x) :
    unfit Person.akiva m := by
  exact ⟨rfl,fun hr => h.2 (bridge .unripe hr)⟩

theorem converseOpen (t : Prop) :
    ∃ m, exceptions m ∧ (∀ x, m.ritual x → m.tithe x) ∧ unfit Person.akiva m ∧
      (exempt «shimon-bar-yochai» m ↔ ¬ t) := by
  refine ⟨⟨fun _ => False, fun x => x ≠ .unripe ∨ t⟩, ?_⟩
  simp [exceptions, unfit, exempt]
  exact fun _ h => Or.inl h

theorem missingPremise (m : Tests) (h : unfit Person.akiva m) :
    exempt «shimon-bar-yochai» m ↔ (m.tithe .unripe → m.ritual .unripe) := by
  simp [exempt, h.2]

-- The two almond accounts use different tests. A detached shell is a
-- necessary condition in the second, without claiming sufficiency.
def initial (bitter large : Prop) :=
  (bitter ∧ ¬ large) ∨ (¬ bitter ∧ large)

def allowedByReport (reporter father : Person) (bitter detached : Prop) :=
  reporter = «rabbi-yishmael-b-yose» ∧ father = «rabbi-yose-b-chalafta» ∧
  ¬ bitter ∧ detached

theorem excludedCases (b l d : Prop) :
    (initial b l ∧ ¬ allowedByReport «rabbi-yishmael-b-yose» «rabbi-yose-b-chalafta» b d) ↔
      (b ∧ ¬ l) ∨ (¬ b ∧ l ∧ ¬ d) := by
  unfold initial allowedByReport
  grind

theorem sweetCompatibility (large detached : Prop) :
    (initial False large →
      allowedByReport «rabbi-yishmael-b-yose» «rabbi-yose-b-chalafta» False detached) ↔
    (large → detached) := by
  simp [initial, allowedByReport]

end Talmud.OrchardTithes

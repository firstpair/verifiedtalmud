import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 4:8:1,4. Two explanations of the difference between a bare sale
and a gift. A dedication is the test case. The transmitted Gemara lacks
אלא in the final quotation of Shimon. Avoid deciding which trees pass.
MODELING: inclusion means that all of the otherwise excluded accessories
follow the field, not that a particular tree is present.
-/

namespace Talmud.GiftScope
open Catalog

inductive Transfer where | sale | gift | dedication
open Transfer

def observed (broad : Transfer → Prop) := ¬broad sale ∧ broad gift

/-- Two explanations with the same observations. Only one explicitly
supplies a further implication for dedication in the opening discussion. -/
def explains (teacher : Person) (broad : Transfer → Prop) :=
  observed broad ∧ ((teacher = «rav» ∧ (broad gift → broad dedication)) ∨
    teacher = «rabbi-yonatan»)

theorem ravExtends (p : Transfer → Prop) (h : explains «rav» p) :
    ∀ t, p t ↔ t ≠ sale := by
  simp [explains, observed, «rav», «rabbi-yonatan»] at h
  intro t
  cases t <;> simp [h.1.1, h.1.2] <;> grind

theorem asymmetry (p : Transfer → Prop) :
    (explains «rabbi-yonatan» p ∧ ¬explains «rav» p) ↔
      observed p ∧ ¬p dedication := by
  simp [explains, observed, «rav», «rabbi-yonatan»]
  grind

theorem buyerReadingOpen (extra : Prop) :
    ∃ p, explains «rabbi-yonatan» p ∧ (p dedication ↔ extra) := by
  refine ⟨fun t => t = gift ∨ (t = dedication ∧ extra), ?_⟩
  simp [explains, observed]

theorem singleProbe (p q : Transfer → Prop)
    (a : explains «rav» p) (b : explains «rabbi-yonatan» q) :
    (∃ t, p t ∧ ¬q t) ↔ ¬q dedication := by
  constructor
  · rintro ⟨t, hp, hq⟩
    cases t with
    | sale => exact False.elim (a.1.1 hp)
    | gift => exact False.elim (hq b.1.2)
    | dedication => exact hq
  · intro h
    exact ⟨dedication, (ravExtends p a dedication).mpr (by simp), h⟩

/-- The field is sold with the installation retained, or the installation
itself is sold separately. Reservation language pertains only to the first. -/
def purchaseNeeded (view : Option Person) (separate express : Prop) :=
  (view = some «rabbi-akiva» ∧ ¬separate ∧ ¬express) ∨
  (view = none ∧ separate)

theorem accessAgreement (separate express : Prop) :
    (purchaseNeeded (some «rabbi-akiva») separate express ↔
      purchaseNeeded none separate express) ↔ ¬separate ∧ express := by
  simp [purchaseNeeded]
  grind

theorem noClause (separate : Prop) :
    purchaseNeeded (some «rabbi-akiva») separate False ↔
      ¬purchaseNeeded none separate False := by
  simp [purchaseNeeded]

end Talmud.GiftScope

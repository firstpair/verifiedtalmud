import VerifiedTalmud.Catalog

namespace Talmud.DomesticAccounting
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:4:1–2.
MODELING: Distinguish appointment to manage affairs as shopkeeper or steward from ordinary household work. The tests concern the stated basis for an oath only. The discussion of broken vessels appeals to domestic peace but is not another oath case. -/

def oath (p : Option Person) (shop trust spinning dough : Prop) :=
  shop ∨ trust ∨ (p=some Person.eliezer ∧ (spinning ∨ dough))

theorem gap (s t f d : Prop) :
    (oath (some Person.eliezer) s t f d ∧ ¬oath none s t f d) ↔ ¬s ∧ ¬t ∧ (f ∨ d) := by
  unfold oath
  grind

theorem agreement (s t : Prop) :
    (∀ f d, oath (some Person.eliezer) s t f d ↔ oath none s t f d) ↔ s ∨ t := by
  constructor
  · intro h
    have a := h True False
    unfold oath at *
    grind
  · unfold oath
    grind

theorem noRecovery :
    ¬∃ g : Prop → Prop, ∀ s t f d, g (oath (some Person.eliezer) s t f d) ↔ oath none s t f d := by
  rintro ⟨g,h⟩
  have x := h True False False False
  have y := h False False False True
  simp [oath] at x y
  contradiction

end Talmud.DomesticAccounting

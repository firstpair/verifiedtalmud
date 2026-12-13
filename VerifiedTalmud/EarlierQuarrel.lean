import VerifiedTalmud.Catalog

namespace Talmud.EarlierQuarrel
open Catalog

/- SOURCE: Yevamot 26a:4–6.
MODELING: Compare only the divorce cases raised by Hillel before Ashi. Two proposed reconciliations remain separate. The second assumes no earlier quarrel and distinguishes who initiated a later one. -/

def exchange (asker listener : Person) :=
  asker = «rav-hillel» ∧ listener = «rav-ashi»
def timing (asker listener : Person) (early : Prop) :=
  exchange asker listener ∧ ¬ early
def initiator (asker listener : Person) (early he : Prop) :=
  exchange asker listener ∧ ¬ early ∧ ¬ he

theorem separate (early he : Prop) :
    timing «rav-hillel» «rav-ashi» early ∧ ¬ initiator «rav-hillel» «rav-ashi» early he ↔
    ¬ early ∧ he := by
  by_cases a : early <;> simp [timing,initiator,exchange,a]

theorem noSingleRule :
    ¬ ∃ p : Prop → Prop, ∀ he : Prop,
      p False ↔ initiator «rav-hillel» «rav-ashi» False he := by
  rintro ⟨p,h⟩
  have a := h True
  have b := h False
  simp [initiator,exchange] at a b
  exact a b

theorem permissionCompatible (early he : Prop) :
    (timing «rav-hillel» «rav-ashi» early ∧ initiator «rav-hillel» «rav-ashi» early he) ↔
    ¬ early ∧ ¬ he := by
  simp [timing,initiator,exchange]

end Talmud.EarlierQuarrel

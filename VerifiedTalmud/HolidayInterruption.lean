import VerifiedTalmud.Catalog

namespace Talmud.HolidayInterruption
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:8:7.
MODELING: Samuel’s eight-day case. Contrast the festival interruption of fixed periods with the stated alternative signs in parental mourning. No fixed parental deadline assumed. -/

def reported (p : Person) (elapsed : Nat) (festival : Prop) := p=«rebbi-samuel-b-eudaimon» ∧ elapsed=8 ∧ festival

def ordinary (elapsed : Nat) (festival : Prop) := 30≤elapsed ∨ festival

def parental (growth : Prop) (complaint : Prop) := growth ∨ complaint

theorem distinctOutcome (elapsed : Nat) (growth : Prop) (complaint : Prop) (festival : Prop) : reported «rebbi-samuel-b-eudaimon» elapsed festival → (ordinary elapsed festival ∧ ¬parental growth complaint ↔ ¬growth ∧ ¬complaint) := by
  unfold reported ordinary parental at *
  grind

theorem sourceOfInterruption (elapsed : Nat) (festival : Prop) : reported «rebbi-samuel-b-eudaimon» elapsed festival → ¬ordinary elapsed False ∧ ordinary elapsed festival := by
  unfold reported ordinary at *
  grind

end Talmud.HolidayInterruption

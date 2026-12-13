import VerifiedTalmud.Catalog

namespace Talmud.RainVowEndpoints
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 8:5:1.
MODELING: Use time instants immediately at fulfillment of the respective endpoints. Distinguish the second rain from its expected time and the two readings of cessation. -/

def timeRule (p : Person) (now : Nat) (scheduled : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ scheduled≤now

def eventRule (now : Nat) (actual : Nat) := actual≤now

def month (p : Person) (now : Nat) (nisan : Nat) := p=«rabbi-meir» ∧ nisan≤now

def feast (p : Person) (now : Nat) (passover : Nat) := p=«rabbi-yehudah-b-ilai» ∧ passover≤now

theorem lateSecondRain (now : Nat) (scheduled : Nat) (actual : Nat) : timeRule «rabban-shimon-b-gamliel-(ii)» now scheduled ∧ ¬eventRule now actual ↔ scheduled≤now ∧ now<actual := by
  unfold timeRule eventRule at *
  grind

theorem differentCessationDates (now : Nat) (passover : Nat) (nisan : Nat) : passover≤nisan → (¬(feast «rabbi-yehudah-b-ilai» now passover ↔ month «rabbi-meir» now nisan) ↔ passover≤now ∧ now<nisan) := by
  unfold month feast at *
  grind

end Talmud.RainVowEndpoints

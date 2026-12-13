import VerifiedTalmud.Catalog

namespace Talmud.OilAuthority
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:4:12.
MODELING: Samuel distinguishes Simlai’s personal position from his transmission of a decision of Rabbi and his court. -/

def report (p : Person) (personal : Prop) (court : Prop) := p=«simlai-the-southerner» ∧ court ∧ ¬personal

def objection (dissenter : Prop) (personal : Prop) := dissenter ∧ personal

theorem personalObjection (dissenter : Prop) (personal : Prop) (court : Prop) : report «simlai-the-southerner» personal court → dissenter → ¬objection dissenter personal := by
  unfold report objection at *
  grind

theorem attributionGap (dissenter : Prop) (personal : Prop) (court : Prop) : report «simlai-the-southerner» personal court → dissenter → ¬(court → ¬dissenter) := by
  unfold report at *
  grind

end Talmud.OilAuthority

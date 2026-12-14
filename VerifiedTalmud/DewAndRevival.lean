import VerifiedTalmud.Catalog

namespace Talmud.DewAndRevival
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:2:3.
MODELING: Model Yehuda bar Pazi's explanation on the view that Elijah's restriction included dew. Vow means that restriction remains effective. -/

def need (p : Person) (revived : Prop) (dew : Prop) := p=«rabbi-yehudah-b-pazi» ∧ (revived → dew)

def bar (p : Person) (dew : Prop) (vow : Prop) := p=«elijah» ∧ (vow → ¬dew)

theorem releaseRequired (revived : Prop) (dew : Prop) (vow : Prop) : need «rabbi-yehudah-b-pazi» revived dew → bar «elijah» dew vow → revived → ¬vow := by
  unfold need bar at *
  grind

theorem limitsOfRelease (dew : Prop) (vow : Prop) : ¬vow → dew → bar «elijah» dew vow ∧ ∀ b : Prop, need «rabbi-yehudah-b-pazi» b dew := by
  unfold need bar at *
  grind

end Talmud.DewAndRevival

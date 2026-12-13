import VerifiedTalmud.Catalog

namespace Talmud.BlessingBeforeBread
open Catalog

/- SOURCE: Berakhot 48b:7.
MODELING: Assume the blessing is pronounced while the object can be called bread. Model Isaac's argument as requiring that description before consumption. -/

def nameRule (blessing : Nat) (eating : Nat) (validName : Prop) := validName → blessing<eating

def command (validName : Prop) := validName

theorem ordering (blessing : Nat) (eating : Nat) (validName : Prop) : nameRule blessing eating validName → command validName → ¬eating≤blessing := by
  unfold nameRule command at *
  grind

theorem noUniqueInstant (blessing : Nat) (eating : Nat) (validName : Prop) : nameRule blessing eating validName → command validName → ∀ t : Nat, t<blessing → nameRule t eating True := by
  unfold nameRule command at *
  grind

end Talmud.BlessingBeforeBread

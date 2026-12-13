import VerifiedTalmud.Catalog

namespace Talmud.WaitingDistinctions
open Catalog

/- SOURCE: Eruvin 47a:14–16.
MODELING: For a new betrothal use Yehuda’s explicit permission for previously married women and Yose's mourning exception. For immediate marriage use the previously betrothed case with Judah's regional limitation. -/

def betrothal (p : Person) (widow : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬widow

def marriage (p : Person) (previouslyMarried : Prop) (judea : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬previouslyMarried ∧ ¬judea

theorem distinctObstacles (previouslyMarried : Prop) (judea : Prop) (widow : Prop) : ¬previouslyMarried → (¬(betrothal «rabbi-yose-b-chalafta» widow ↔ marriage «rabbi-yehudah-b-ilai» previouslyMarried judea) ↔ ¬(widow ↔ judea)) := by
  unfold betrothal marriage at *
  grind

theorem commonPermission (previouslyMarried : Prop) (judea : Prop) (widow : Prop) : betrothal «rabbi-yose-b-chalafta» widow ∧ marriage «rabbi-yehudah-b-ilai» previouslyMarried judea ↔ ¬widow ∧ ¬previouslyMarried ∧ ¬judea := by
  unfold betrothal marriage at *
  grind

end Talmud.WaitingDistinctions

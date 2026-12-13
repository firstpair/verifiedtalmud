import VerifiedTalmud.Catalog
/-! 27a:15. DISPUTE In the report through Yitzḥak bar Yosef, compare a wrong level with an irregular application on the correct level. -/
namespace Talmud.WrongAltarLevel
open Catalog

def collect (p : Person) (required actual : Bool) := p = «shimon-bar-yochai» ∧ required ≠ actual

theorem disagreement (a b : Bool) :
    (collect «shimon-bar-yochai» a b ∧ ¬collect «rabbi-yose-b-chalafta» a b) ↔ a ≠ b := by
  simp [collect,show «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» by decide]

theorem interchange (a b : Bool) :
    (collect «shimon-bar-yochai» a b ↔ collect «shimon-bar-yochai» (!a) (!b)) ∧ (collect «rabbi-yose-b-chalafta» a b ↔ collect «rabbi-yose-b-chalafta» (!a) (!b)) := by
  cases a <;> cases b <;> simp [collect]

end Talmud.WrongAltarLevel

import VerifiedTalmud.Catalog
/-! 137a:1–2. Sanctity and sale. Simple from simple. -/
namespace Talmud.SimpleFromSimple
open Catalog

def paragraph1 : List String := ["בקדושה", "ומכירה", "והנך", "נפישין"]
def paragraph2 : List String := ["פשוט", "מפשוט", "עדיף", "ליה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev prefers3699 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["בקדושה", "ומכירה", "והנך", "נפישין"]) ∧
    (prefers3699 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["פשוט", "מפשוט", "עדיף", "ליה:"]) ∧
    (prefers3699 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SimpleFromSimple

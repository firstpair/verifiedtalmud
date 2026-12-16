import VerifiedTalmud.Catalog
/-! 6b:1–2. Rav’s objection on 6a continues here. Consecration in error before the vessel stage leaves the meal offering ordinary. Burning excludes reversion to ordinary status. With distinct event times the witnesses must then have come later. -/
namespace Talmud.TheOfferingBeforeTheServiceVessel
open Catalog

def paragraph1 : List String := ["האומרת", "טמאה", "אני", "ושבאו", "לה", "עדים", "שהיא", "טמאה"]
def paragraph2 : List String := ["דאתו", "עדים", "אימת", "אילימא", "מקמי", "דתקדוש", "תיפוק", "לחולין"]

def words : List String := paragraph1 ++ paragraph2
abbrev ordinary253 (testimony vessel : Nat) := testimony < vessel

theorem textualCase (w s : Nat) :
    ((words.drop 3).take 5 = ["ושבאו", "לה", "עדים", "שהיא", "טמאה"] ∧
     (words.drop 11).take 5 = ["אילימא", "מקמי", "דתקדוש", "תיפוק", "לחולין"]) ∧
    (w + 1 ≤ s → ordinary253 w s) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary253
  omega

theorem consequence (w s : Nat) :
    ((words.drop 8).take 8 = ["דאתו", "עדים", "אימת", "אילימא", "מקמי", "דתקדוש", "תיפוק", "לחולין"]) ∧
    (¬ ordinary253 w s → w ≠ s → s < w) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary253
  omega

end Talmud.TheOfferingBeforeTheServiceVessel

import VerifiedTalmud.Catalog
/-! 71a:6–8. The first flag marks impurity concerning the Temple or consecrated food, the second Rabbi Yehuda HaNasi’s view. Since the ḥayya already includes the behema, the word behema is free for Rabbi’s derivation; without it any impurity would oblige the sliding-scale offering. The flags are as above. By the shared word, as below it concerns impurity of holy things, so here too: only that impurity obliges the offering. -/
namespace Talmud.BehemaInsideHayya
open Catalog

def paragraph6 : List String := ["בהמה", "טמאה", "בכלל", "חיה", "טמאה", "לכדרבי"]
def paragraph7 : List String := ["דתניא", "רבי", "אומר", "אקרא", "אני", "חיה", "בהמה", "למה", "נאמרה"]
def paragraph8 : List String := ["נאמרה", "כאן", "בהמה", "טמאה", "ונאמר", "להלן", "בהמה", "טמאה", "מה", "להלן", "טומאת", "קדש", "אף", "כאן", "טומאת", "קדש"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev slidingOfferingLiable (holyImpurity followsRebbi : Bool) : Bool := holyImpurity || !followsRebbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["בהמה", "טמאה", "בכלל", "חיה", "טמאה", "לכדרבי"]) ∧
    (slidingOfferingLiable h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 23).take 8 = ["מה", "להלן", "טומאת", "קדש", "אף", "כאן", "טומאת", "קדש"]) ∧
    (slidingOfferingLiable h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BehemaInsideHayya

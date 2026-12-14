import VerifiedTalmud.Catalog
/-! 63b:5–6. The first flag marks the strict standard of teruma rather than a nazirite or one bringing the Paschal lamb; the second marks a road with room to pass around the corpse. With room to pass, even for teruma he is presumed not to have touched it. -/
namespace Talmud.CorpseAcrossTheRoad
open Catalog

def paragraph5 : List String := ["ת\"ר", "המוצא", "מת", "מוטל", "לרחבה", "של", "דרך", "לתרומה", "טמא", "ובנזיר", "ובעושה", "פסח", "טהור", "בד\"א", "שאין", "לו", "מקום", "לעבור"]
def paragraph6 : List String := ["אבל", "יש", "לו", "מקום", "לעבור", "אף", "לתרומה", "טהור"]

def words : List String := paragraph5 ++ paragraph6
abbrev impure (forTeruma roomToPass : Bool) : Bool := forTeruma && !roomToPass

theorem textualCase (t : Bool) :
    ((words.drop 7).take 6 = ["לתרומה", "טמא", "ובנזיר", "ובעושה", "פסח", "טהור"]) ∧
    (impure t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 18).take 5 = ["אבל", "יש", "לו", "מקום", "לעבור"]) ∧
    (impure t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CorpseAcrossTheRoad

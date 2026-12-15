import VerifiedTalmud.Catalog
/-! 53b:6–7. The first flag marks a stain within the same day, the second within twenty-four hours, the third Rabbi’s view. Rabbi attributes the stain to the sighting if it is within twenty-four hours. The flags are as before. Rabbi Shimon ben Elazar attributes it only within her day; Rabbi says that his colleague’s words seem better than his own. -/
namespace Talmud.StainAttributedToHerSighting
open Catalog

def paragraph6 : List String := ["ת\"ר", "ראתה", "כתם", "ואחר", "כך", "ראתה", "דם", "תולה", "כתמה", "בראייתה", "מעת", "לעת", "דברי", "רבי"]
def paragraph7 : List String := ["ר\"ש", "בן", "אלעזר", "אומר", "יומו", "א\"ר", "נראין", "דבריו", "מדברי", "שהוא", "מתקנה", "ואני", "מעוותה"]

def words : List String := paragraph6 ++ paragraph7
abbrev attributes (withinHerDay within24Hours rabbiView : Bool) : Bool := if rabbiView then within24Hours else withinHerDay

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 13).take 1 = ["רבי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 14).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (d h : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 7).take 7 = ["תולה", "כתמה", "בראייתה", "מעת", "לעת", "דברי", "רבי"]) ∧
    (attributes d h true = h) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

theorem consequence (d h : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 14).take 5 = ["ר\"ש", "בן", "אלעזר", "אומר", "יומו"]) ∧
    (attributes d h false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.StainAttributedToHerSighting

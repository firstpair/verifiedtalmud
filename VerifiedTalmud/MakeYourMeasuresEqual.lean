import VerifiedTalmud.Catalog
/-! 72a:9–10. The flags are whether the case is equated for impurity and for the offering. Impurity is a stringency and exemption by the offering would be a leniency. -/
namespace Talmud.MakeYourMeasuresEqual
open Catalog

def paragraph9 : List String := ["אמרו", "להם", "בית", "שמאי", "השוו", "מדותיכם", "אם", "שיוה", "לו", "לטומאה", "ישוה", "לו", "לקרבן", "ואם", "לא", "שיוה", "לו", "לקרבן", "לא", "ישוה", "לו", "לטומאה"]
def paragraph10 : List String := ["אמרו", "להם", "ב\"ה", "אם", "הביאנוהו", "לידי", "טומאה", "להחמיר", "לא", "נביאהו", "לידי", "קרבן", "להקל"]

def words : List String := paragraph9 ++ paragraph10
abbrev consistent (impurity offering : Bool) := impurity == offering
abbrev extended (stringency : Bool) := stringency

theorem textualCase (i o : Bool) :
    ((words.drop 6).take 7 = ["אם", "שיוה", "לו", "לטומאה", "ישוה", "לו", "לקרבן"]) ∧
    (consistent i o = true ↔ i = o) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence  :
    ((words.drop 25).take 5 = ["אם", "הביאנוהו", "לידי", "טומאה", "להחמיר"]) ∧
    (extended true = true ∧ extended false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MakeYourMeasuresEqual

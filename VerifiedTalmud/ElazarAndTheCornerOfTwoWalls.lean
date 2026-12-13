import VerifiedTalmud.Catalog
/-! 19a:12. Model the minimum length as shared across the two walls, with positive contributions and the width requirement held separately. At least one wall must contribute a full length unit. With upper bounds of one unit on each wall, the minimum total forces an equal split. The stone and corner requirements are assumed throughout. -/
namespace Talmud.ElazarAndTheCornerOfTwoWalls
open Catalog

def words : List String := ["בנגעי", "בתים", "כי", "הא", "פלוגתא", "דרבי", "אלעזר", "ברבי", "שמעון", "ורבנן", "דתנן", "ר\"א", "בר\"ש", "אומר", "לעולם", "אין", "הבית", "טמא", "עד", "שיראה", "כשני", "גריסין", "על", "שני", "אבנים", "בשני", "כותלים", "בקרן", "זוית", "ארכו", "כשני", "גריסין", "ורחבו", "כגריס"]

abbrev spans (u left right width : Nat) := 0 < left ∧ 0 < right ∧ 2*u ≤ left + right ∧ u ≤ width

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 5).take 4 = ["דרבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (u l r w : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 22).take 7 = ["על", "שני", "אבנים", "בשני", "כותלים", "בקרן", "זוית"] ∧
     (words.drop 29).take 5 = ["ארכו", "כשני", "גריסין", "ורחבו", "כגריס"]) ∧
    (spans u l r w → l < u → u < r) := by
  refine ⟨by decide, ?_⟩
  unfold spans
  omega

theorem consequence (u l r w : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 20).take 5 = ["כשני", "גריסין", "על", "שני", "אבנים"] ∧
     (words.drop 25).take 4 = ["בשני", "כותלים", "בקרן", "זוית"]) ∧
    (spans u l r w → l ≤ u → r ≤ u → l = r ∧ r = u) := by
  refine ⟨by decide, ?_⟩
  unfold spans
  omega

end Talmud.ElazarAndTheCornerOfTwoWalls

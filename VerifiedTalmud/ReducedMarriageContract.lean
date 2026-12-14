import VerifiedTalmud.Catalog
/-! 56b:6–7. Even when reduced by stipulation, the stipulation is void, so she still has the full contract; the flags mark a marriage contract of Torah law and a reduction. Rabbi Meir holds the marriage contract is by Torah law, so a stipulation against it is void. -/
namespace Talmud.ReducedMarriageContract
open Catalog

def paragraph6 : List String := ["ר'", "מאיר", "אומר", "כל", "הפוחת", "וכו':", "כל", "הפוחת", "אפי'", "בתנאה", "אלמא", "קסבר", "תנאו", "בטל", "ואית", "לה", "וכיון", "דאמר", "לה", "לית", "ליך", "אלא", "מנה", "לא", "סמכא", "דעתה", "והויא", "לה", "בעילתו", "בעילת", "זנות"]
def paragraph7 : List String := ["והא", "שמעינן", "ליה", "לרבי", "מאיר", "דאמר", "כל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל", "הא", "בדרבנן", "תנאו", "קיים", "קסבר", "ר'", "מאיר", "כתובה", "דאורייתא:"]

def words : List String := paragraph6 ++ paragraph7
abbrev reductionVoid (fromTorah reduced : Bool) : Bool := fromTorah && reduced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 34).take 2 = ["לרבי", "מאיר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 4 = ["אלמא", "קסבר", "תנאו", "בטל"]) ∧
    (reductionVoid true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 52).take 2 = ["כתובה", "דאורייתא:"]) ∧
    (reductionVoid k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ReducedMarriageContract

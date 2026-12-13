import VerifiedTalmud.Catalog
/-! 17a:5–7. Take the two inputs to mean that the offspring’s kind is accounted for by the mother or by the father. In the proposed model, counting paternal descent changes the match exactly when only the father accounts for the kind. This captures the ewe and buck example. The earlier proposal required a matching kind for the parent and firstborn. In the later comparison, holding the maternal match fixed does not determine the result under the position that counts the father. -/
namespace Talmud.HoshayaAndTheAlternativeGroundsForLiability
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רב", "הושעיא", "לרבה", "כי", "עיילת", "לקמיה", "דרב", "הונא", "בעי", "מיניה", "ר'", "מאיר", "מיחייב", "למאי", "אילימא", "לבכורה", "ולית", "ליה", "לרבי", "מאיר", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "עד", "שיהא", "הוא", "שור", "ובכורו", "שור"]
def paragraph6 : List String := ["אלא", "לראשית", "הגז", "ולית", "ליה", "הא", "דתנא", "דבי", "רבי", "ישמעאל", "כבשים", "שצמרן", "קשה", "פטורין", "מראשית", "הגז", "שנאמר", "(איוב", "לא,", "כ)", "ומגז", "כבשי", "יתחמם"]
def paragraph7 : List String := ["אמר", "ליה", "ניחזי", "אנן", "הכא", "במאי", "עסקינן", "ברחל", "שילדה", "מין", "עז", "ואביו", "תייש", "ובחוששין", "לזרע", "האב", "לענין", "אותו", "ואת", "בנו", "קמיפלגי", "דר'", "מאיר", "סבר", "חוששין", "לזרע", "האב", "ורבנן", "סברי", "אין", "חוששין", "לזרע", "האב"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def matchKind (countFather ewe buck : Bool) := ewe || (countFather && buck)

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 2).take 2 = ["רב", "הושעיא"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 2 = ["דרב", "הונא"]) else
  if p = «rabbi-meir» then decide ((words.drop 20).take 2 = ["לרבי", "מאיר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 42).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 64).take 6 = ["ברחל", "שילדה", "מין", "עז", "ואביו", "תייש"] ∧
     (words.drop 81).take 3 = ["חוששין", "לזרע", "האב"] ∧
     (words.drop 84).take 6 = ["ורבנן", "סברי", "אין", "חוששין", "לזרע", "האב"]) ∧
    (matchKind true m f ≠ matchKind false m f ↔ m = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence  :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 73).take 5 = ["לענין", "אותו", "ואת", "בנו", "קמיפלגי"] ∧
     (words.drop 64).take 6 = ["ברחל", "שילדה", "מין", "עז", "ואביו", "תייש"] ∧
     (words.drop 28).take 6 = ["עד", "שיהא", "הוא", "שור", "ובכורו", "שור"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ m p, f m = matchKind true m p) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h false false).symm.trans (h false true); contradiction

end Talmud.HoshayaAndTheAlternativeGroundsForLiability

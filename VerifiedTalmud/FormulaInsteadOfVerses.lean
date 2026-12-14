import VerifiedTalmud.Catalog
/-! 35a:5–6. Rav’s ruling lets the formula stand for the verses. The reason is therefore the length of the blessings. Some limited the ruling to an individual. Rabbi Yehoshua ben Levi applies it to the congregation as well. -/
namespace Talmud.FormulaInsteadOfVerses
open Catalog

def paragraph5 : List String := ["מאי", "שנא", "הני", "אילימא", "משום", "דנפישי", "קראי", "והאמר", "רב", "חננאל", "אמר", "רב", "כיון", "שאמר", "ובתורתך", "כתוב", "לאמר", "שוב", "אינו", "צריך", "אלא", "משום", "דאוושי", "ברכות"]
def paragraph6 : List String := ["גופא", "אמר", "רב", "חננאל", "אמר", "רב", "כיון", "שאמר", "ובתורתך", "כתוב", "לאמר", "שוב", "אינו", "צריך", "סבור", "מינה", "הני", "מילי", "ביחיד", "אבל", "בצבור", "לא", "אתמר", "אמר", "ר'", "יהושע", "בן", "לוי", "אחד", "יחיד", "אחד", "צבור", "כיון", "שאמר", "ובתורתך", "כתוב", "לאמר", "שוב", "אינו", "צריך"]

def words : List String := paragraph5 ++ paragraph6
abbrev verseReason (manyVerses formulaSuffices : Bool) := manyVerses && !formulaSuffices
abbrev exempt (said alone inCongregation : Bool) := said && (alone || inCongregation)

def inPassage (p : Person) : Bool :=
  if p = «rav-chananel» then decide ((words.drop 8).take 2 = ["רב", "חננאל"]) else
  if p = «rav» then decide ((words.drop 10).take 4 = ["אמר", "רב", "כיון", "שאמר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 49).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 3).take 4 = ["אילימא", "משום", "דנפישי", "קראי"] ∧
     (words.drop 20).take 4 = ["אלא", "משום", "דאוושי", "ברכות"]) ∧
    (verseReason m f = true ↔ m = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (s a c : Bool) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 52).take 12 = ["אחד", "יחיד", "אחד", "צבור", "כיון", "שאמר", "ובתורתך", "כתוב", "לאמר", "שוב", "אינו", "צריך"]) ∧
    (exempt s a c = true ↔ s = true ∧ (a = true ∨ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> cases c <;> decide

end Talmud.FormulaInsteadOfVerses

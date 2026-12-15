import VerifiedTalmud.Catalog
/-! 61a:7–8. First flag: an Israelite; second: a slave. “Speak to the children of Israel” excludes gentiles; “and say to them” includes slaves. Paragraph numbers are Hebrew; the English is shifted by one after the chapter-closing line at 61a:5. First flag: the person is a slave; second: the context is vows. For vows the verse limits it to one who owns his soul, excluding a slave; without a verse we would say the same for naziriteship. -/
namespace Talmud.NaziriteshipForSlavesNotGentiles
open Catalog

def paragraph7 : List String := ["גמ׳", "קתני", "הכותים", "אין", "להם", "נזירות", "מנא", "הני", "מילי", "דתנו", "רבנן", "(במדבר", "ו,", "ב)", "דבר", "אל", "בני", "ישראל", "ולא", "לעובדי", "כוכבים", "ואמרת", "אליהם", "לרבות", "את", "העבדים", "למה", "לי", "קרא", "האמרת", "כל", "מצוה", "שהאשה", "חייבת", "בה", "עבד", "חייב", "בה"]
def paragraph8 : List String := ["אמר", "רבא", "שאני", "הכא", "דאמר", "קרא", "(במדבר", "ל,", "ג)", "לאסור", "איסר", "על", "נפשו", "במי", "שנפשו", "קנויה", "לו", "יצא", "עבד", "שאין", "נפשו", "קנויה", "לו", "הואיל", "ואין", "נפשו", "קנויה", "לו", "אימא", "גבי", "נזיר", "נמי", "לא", "קמשמע", "לן"]

def words : List String := paragraph7 ++ paragraph8
abbrev canVowNazir (israelite slave : Bool) : Bool := israelite || slave
abbrev ownsSoul (slave : Bool) (forVows : Bool) : Bool := !(slave && forVows)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 39).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 7 = ["דבר", "אל", "בני", "ישראל", "ולא", "לעובדי", "כוכבים"]) ∧
    (canVowNazir true s = true ∧ canVowNazir false true = true ∧ canVowNazir false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 47).take 10 = ["לאסור", "איסר", "על", "נפשו", "במי", "שנפשו", "קנויה", "לו", "יצא", "עבד"]) ∧
    (ownsSoul true true = false ∧ ownsSoul true false = true ∧ ownsSoul false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.NaziriteshipForSlavesNotGentiles

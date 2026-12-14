import VerifiedTalmud.Catalog
/-! 95b:4–5. The first flag marks his own wife and the second Rabbi Yosei’s view. On the first tanna’s view the brother-in-law’s wife is forbidden. Both women are permitted. The Gemara then objects to the reading from the wording of his rule. -/
namespace Talmud.WifeAndBrotherInLawsWife
open Catalog

def paragraph4 : List String := ["רבי", "יוסי", "אומר", "כל", "שפוסל", "וכו':", "מאי", "קאמר", "ר'", "יוסי", "אילימא", "דקאמר", "תנא", "קמא", "דאזיל", "אשתו", "וגיסו", "למדינת", "הים", "אשת", "גיסו", "אסירא", "ואשתו", "שריא"]
def paragraph5 : List String := ["וקא\"ל", "רבי", "יוסי", "כי", "היכי", "דאשתו", "שריא", "אשת", "גיסו", "נמי", "שריא", "אי", "הכי", "כל", "שאין", "פוסל", "ע\"י", "אחרים", "אין", "פוסל", "ע\"י", "עצמו", "כל", "שאין", "פוסל", "ע\"י", "עצמו", "אינו", "פוסל", "ע\"י", "אחרים", "מיבעיא", "ליה"]

def words : List String := paragraph4 ++ paragraph5
abbrev permitted (ownWife yose : Bool) := ownWife || yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 5 = ["אשת", "גיסו", "אסירא", "ואשתו", "שריא"]) ∧
    (permitted true y = true ∧ permitted false false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 8 = ["כי", "היכי", "דאשתו", "שריא", "אשת", "גיסו", "נמי", "שריא"]) ∧
    (permitted w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WifeAndBrotherInLawsWife

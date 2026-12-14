import VerifiedTalmud.Catalog
/-! 117a:3–7. The flags mark the verse “all the fat”, the verse “as it is removed from the ox”, a part found in the ox, and a part called fat. Rabbi Yannai derived misuse from “as it is removed”; Rabbi Ḥanina preferred Rebbi’s “all the fat”. From “fat” alone the lobe and kidneys, which are not fat, would be excluded. From “as it is removed” alone the fat-tail, which the ox lacks, would be excluded. Together the verses cover both. -/
namespace Talmud.AllFatAndAsItIsRemoved
open Catalog

def paragraph3 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "ר'", "ינאי", "דאמר", "קרא", "(ויקרא", "ד,", "י)", "כאשר", "יורם", "משור", "זבח", "השלמים", "וכי", "מה", "למדנו", "משור", "זבח", "השלמים", "מעתה"]
def paragraph4 : List String := ["הרי", "זה", "בא", "ללמד", "ונמצא", "למד", "מקיש", "שור", "זבח", "השלמים", "לפר", "כהן", "משיח", "מה", "פר", "כהן", "משיח", "יש", "בו", "מעילה", "אף", "שור", "זבח", "השלמים", "יש", "בו", "מעילה"]
def paragraph5 : List String := ["א\"ל", "ר'", "חנינא", "כעורה", "זו", "ששנה", "רבי", "(ויקרא", "ג,", "טז)", "כל", "חלב", "לה'", "לרבות", "אימורי", "קדשים", "קלים", "למעילה"]
def paragraph6 : List String := ["אמר", "אביי", "איצטריך", "דאי", "כתב", "רחמנא", "חלב", "הוה", "אמינא", "חלב", "אין", "יותרת", "ושתי", "כליות", "לא", "כתב", "רחמנא", "כאשר", "יורם"]
def paragraph7 : List String := ["ואי", "כתב", "רחמנא", "כאשר", "יורם", "הוה", "אמינא", "חלב", "אליה", "דליתא", "בשור", "לא", "כתב", "רחמנא", "כל", "חלב"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev coveredBy (allFatVerse asRemovedVerse inOx calledFat : Bool) := (allFatVerse && calledFat) || (asRemovedVerse && inOx)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 6).take 2 = ["ינאי", "דאמר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 53).take 2 = ["חנינא", "כעורה"]) else
  if p = «rabi» then decide ((words.drop 56).take 2 = ["ששנה", "רבי"]) else
  if p = «abaye» then decide ((words.drop 69).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 71).take 13 = ["איצטריך", "דאי", "כתב", "רחמנא", "חלב", "הוה", "אמינא", "חלב", "אין", "יותרת", "ושתי", "כליות", "לא"]) ∧
    (coveredBy true false i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i c : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 93).take 7 = ["הוה", "אמינא", "חלב", "אליה", "דליתא", "בשור", "לא"]) ∧
    (coveredBy false true false c = false ∧ coveredBy true true true c = true ∧ coveredBy true true i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.AllFatAndAsItIsRemoved

import VerifiedTalmud.Catalog
/-! 10b:4. Count the deaths reported in the story at the two entrances separately, one by each house per visit. This models the narrative’s repeated pattern. The request concerns the absence of a third person on arrival. Rabbi Ḥanina bar Ḥama’s presence on the next occasion challenges the literal request. -/
namespace Talmud.TwoDoorsAndAVisitor
open Catalog

def words : List String := ["ה\"ל", "ההיא", "נקרתא", "דהוה", "עיילא", "מביתיה", "לבית", "רבי", "כל", "יומא", "הוה", "מייתי", "תרי", "עבדי", "חד", "קטליה", "אבבא", "דבי", "רבי", "וחד", "קטליה", "אבבא", "דביתיה", "א\"ל", "בעידנא", "דאתינא", "לא", "נשכח", "גבר", "קמך"]
def context10ap14 : List String := ["א\"ל", "אנטונינוס", "לרבי", "בעינא", "דימלוך", "אסוירוס", "ברי", "תחותי", "ותתעביד", "טבריא", "קלניא", "ואי", "אימא", "להו", "חדא", "עבדי", "תרי", "לא", "עבדי", "אייתי", "גברא", "ארכביה", "אחבריה", "ויהב", "ליה", "יונה", "לעילאי", "בידיה", "וא\"ל", "לתתאה", "אימר", "לעילא", "דלמפרח", "מן", "ידיה", "יונה", "אמר", "שמע", "מינה", "הכי", "קאמר", "לי", "את", "בעי", "מינייהו", "דאסוירוס", "ברי", "ימלוך", "תחותי", "ואימא", "ליה", "לאסוירוס", "דתעביד", "טבריא", "קלניא"]
def context10bp5 : List String := ["יומא", "חד", "אשכחיה", "לר'", "חנינא", "בר", "חמא", "דהוה", "יתיב", "אמר", "לא", "אמינא", "לך", "בעידנא", "דאתינא", "לא", "נשכח", "גבר", "קמך", "א\"ל", "לית", "דין", "בר", "איניש", "א\"ל", "אימא", "ליה", "לההוא", "עבדא", "דגני", "אבבא", "דקאים", "וליתי"]


def doors (visits : Nat) := (visits,visits)
def vacant (otherPresent : Bool) := !otherPresent

def inPassage (p : Person) : Bool :=
  if p = «antoninus1» then decide ((context10ap14.drop 1).take 1 = ["אנטונינוס"]) else
  if p = «rabi» then decide ((words.drop 6).take 2 = ["לבית", "רבי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context10bp5.drop 4).take 3 = ["חנינא", "בר", "חמא"]) else
  false

theorem twoEndpoints (n : Nat) :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 3 = ["מביתיה", "לבית", "רבי"] ∧
     (words.drop 12).take 11 = ["תרי", "עבדי", "חד", "קטליה", "אבבא", "דבי", "רבי", "וחד", "קטליה", "אבבא", "דביתיה"]) ∧
    ((doors n).1 + (doors n).2 = 2*n ∧ doors 1 = (1,1)) := by
  refine ⟨by decide, ?_⟩
  simp [doors] <;> omega

theorem visitor (present : Bool) :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 24).take 6 = ["בעידנא", "דאתינא", "לא", "נשכח", "גבר", "קמך"]) ∧
    (vacant present = true ↔ present = false) := by
  refine ⟨by decide, ?_⟩
  cases present <;> decide

end Talmud.TwoDoorsAndAVisitor

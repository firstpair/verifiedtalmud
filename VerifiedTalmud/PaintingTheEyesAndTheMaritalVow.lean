import VerifiedTalmud.Catalog
/-! 81b:6–8. The first flag says it is a vow of affliction, the second that it concerns matters between him and her. Rabbi Yosei treats it as the second, so he annuls it. The first flag says she forbade her intercourse to him, the second that she forbade his to herself. In the first case he compels her; in the second he must annul, since one is not fed what is forbidden to him. Plain Rav Kahana, who says this, is left unnamed. -/
namespace Talmud.PaintingTheEyesAndTheMaritalVow
open Catalog

def paragraph6 : List String := ["מאן", "שמעינן", "דאמר", "שלא", "אכחול", "ושלא", "אפקוס", "דברים", "שבינו", "לבינה", "הויין", "ר'", "יוסי", "וקתני", "דמפר", "משום", "דברים", "שבינו", "לבינה"]
def paragraph7 : List String := ["אמר", "מר", "ושלא", "אשמש", "מטתי", "יפר", "משום", "דברים", "שבינו", "לבינה", "היכי", "דמי", "אילימא", "דאמרה", "הנאת", "תשמישי", "עליך", "למה", "לי", "הפרה", "הא", "משועבדת", "ליה", "אלא", "באומרת", "הנאת", "תשמישך", "עלי", "וכרב", "כהנא"]
def paragraph8 : List String := ["דאמר", "רב", "כהנא", "הנאת", "תשמישי", "עליך", "כופה", "ומשמשתו", "הנאת", "תשמישך", "עלי", "יפר", "שאין", "מאכילין", "את", "האדם", "דבר", "האסור", "לו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev husbandAnnuls (affliction betweenThem : Bool) := affliction || betweenThem
abbrev compels (forbidsHim forbidsHerself : Bool) := forbidsHim && !forbidsHerself

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 3 = ["ר'", "יוסי", "וקתני"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 6 = ["וקתני", "דמפר", "משום", "דברים", "שבינו", "לבינה"]) ∧
    (husbandAnnuls a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 52).take 5 = ["הנאת", "תשמישי", "עליך", "כופה", "ומשמשתו"]) ∧
    (compels true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PaintingTheEyesAndTheMaritalVow

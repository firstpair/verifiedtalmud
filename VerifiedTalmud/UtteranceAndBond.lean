import VerifiedTalmud.Catalog
/-! 20a:6–8, 20a:11. The initial co-occurrence test fails to distinguish the expressions. Abaye instead points to an independent use of utterance without the word oath. Under Rava’s reading the language used selects vow or oath. Distinct wording determines different results even though the same term stands between them. -/
namespace Talmud.UtteranceAndBond
open Catalog

def paragraph6 : List String := ["וממאי", "דמבטא", "שבועה", "דכתיב", "(ויקרא", "ה,", "ד)", "או", "נפש", "כי", "תשבע", "לבטא", "בשפתים", "איסר", "נמי", "דכתיב", "(במדבר", "ל,", "יד)", "כל", "נדר", "וכל", "שבועת", "איסר"]
def paragraph7 : List String := ["אלא", "ממאי", "דאיסר", "מיתפס", "בשבועה", "הוא", "דכתיב", "(במדבר", "ל,", "יא)", "או", "אסרה", "אסר", "על", "נפשה", "בשבועה"]
def paragraph8 : List String := ["מבטא", "נמי", "הכתיב", "(ויקרא", "ה,", "ד)", "לכל", "אשר", "יבטא", "האדם", "בשבועה"]
def paragraph11 : List String := ["היכן", "הטילו", "(במדבר", "ל,", "יא)", "ואם", "בית", "אישה", "נדרה", "או", "אסרה", "אסר", "על", "נפשה", "בשבועה", "וגו'"]
def context20ap9 : List String := ["אלא", "אמר", "אביי", "מבטא", "שבועה", "מהכא", "(במדבר", "ל,", "ז)", "ואם", "היו", "תהיה", "לאיש", "ונדריה", "עליה", "או", "מבטא", "שפתיה", "אשר", "אסרה", "על", "נפשה", "ואילו", "שבועה", "לא", "קאמר", "במאי", "אסרה", "עצמה", "במבטא"]
def context20ap10 : List String := ["רבא", "אמר", "לעולם", "אימא", "לך", "מיתפיס", "בשבועה", "לאו", "כמוציא", "שבועה", "מפיו", "דמי", "והכי", "קאמר", "מבטא", "שבועה", "איסר", "נמי", "שבועה", "אסריה", "דאיסר", "הטילו", "הכתוב", "בין", "נדר", "לשבועה", "הוציאו", "בלשון", "נדר", "נדר", "בלשון", "שבועה", "שבועה"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph11

def evidence (alongside alone : Bool) := (alongside, alone)
def forceOfBond (wordedVow : Bool) := if wordedVow then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context20ap9.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context20ap10.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem parallelExpressions (alone : Bool) :
    (inPassage «abaye» = true ∧
     (context20ap9.drop 22).take 4 = ["ואילו", "שבועה", "לא", "קאמר"] ∧
     (words.drop 13).take 3 = ["איסר", "נמי", "דכתיב"] ∧
     (words.drop 34).take 6 = ["או", "אסרה", "אסר", "על", "נפשה", "בשבועה"] ∧
     (words.drop 46).take 5 = ["לכל", "אשר", "יבטא", "האדם", "בשבועה"]) ∧
    (evidence true true ≠ evidence true alone ↔ alone = false) := by
  refine ⟨by decide, ?_⟩
  cases alone <;> decide

theorem twoPossibleForces (a b : Bool) :
    (inPassage «rava» = true ∧
     (context20ap10.drop 26).take 7 = ["הוציאו", "בלשון", "נדר", "נדר", "בלשון", "שבועה", "שבועה"] ∧
     (words.drop 51).take 2 = ["היכן", "הטילו"] ∧
     (words.drop 56).take 10 = ["ואם", "בית", "אישה", "נדרה", "או", "אסרה", "אסר", "על", "נפשה", "בשבועה"]) ∧
    (forceOfBond a = forceOfBond b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UtteranceAndBond

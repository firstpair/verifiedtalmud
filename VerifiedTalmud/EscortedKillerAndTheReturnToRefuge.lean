import VerifiedTalmud.Catalog
/-! 9b:16–17. The court assigns two Torah scholars; Rabbi Meir adds that the killer himself speaks. Every killer who fled is brought to trial; only one found liable to exile, not an intentional killer, is returned. The first flag marks liability to exile, the second intent. -/
namespace Talmud.EscortedKillerAndTheReturnToRefuge
open Catalog

def paragraph16 : List String := ["ומוסרין", "להן", "שני", "ת\"ח", "שמא", "יהרגנו", "בדרך", "וידברו", "אליו", "רבי", "מאיר", "אומר", "(אף)", "הוא", "מדבר", "ע\"י", "עצמו", "שנאמר", "(דברים", "יט,", "ד)", "וזה", "דבר", "הרוצח"]
def paragraph17 : List String := ["רבי", "יוסי", "בר", "יהודה", "אומר", "בתחלה", "אחד", "שוגג", "ואחד", "מזיד", "מקדימין", "לערי", "מקלט", "וב\"ד", "שולחין", "ומביאין", "אותו", "משם", "מי", "שנתחייב", "מיתה", "בב\"ד", "הרגוהו", "ושלא", "נתחייב", "מיתה", "פטרוהו", "מי", "שנתחייב", "גלות", "מחזירין", "אותו", "למקומו", "שנאמר", "(במדבר", "לה,", "כה)", "והשיבו", "אותו", "העדה", "אל", "עיר", "מקלטו", "וגו':"]

def words : List String := paragraph16 ++ paragraph17
abbrev returnedToRefuge (liableToExile intentional : Bool) := liableToExile && !intentional

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["רבי", "מאיר", "אומר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 25).take 4 = ["יוסי", "בר", "יהודה", "אומר"]) else
  false

theorem textualCase (scholars killer : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 3 = ["ומוסרין", "להן", "שני"]) ∧
    (scholars = 2 → killer = 1 → scholars + killer = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 51).take 6 = ["מי", "שנתחייב", "גלות", "מחזירין", "אותו", "למקומו"]) ∧
    (returnedToRefuge true i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.EscortedKillerAndTheReturnToRefuge

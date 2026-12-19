import VerifiedTalmud.Catalog
/-! 18b:5–6. In the lost-object precedent treat priestly access to the cemetery and the finder’s higher opportunity cost as independent grounds. The elder’s dignity matters when both are absent. Rav Yosef’s king as party conflicts with the litigation restriction. Rabbi Zeira’s prince alone has ordinary rank. In the final arrangement the king attends for honor and leaves the judging to the court. -/
namespace Talmud.DignityAtTheHearing
open Catalog

def paragraph5 : List String := ["מעיד", "ומעידין", "אותו:", "מעיד", "והתניא", "(דברים", "כב,", "א)", "והתעלמת", "פעמים", "שאתה", "מתעלם", "ופעמים", "שאי", "אתה", "מתעלם", "הא", "כיצד"]
def paragraph6 : List String := ["כהן", "והוא", "בבית", "הקברות", "זקן", "ואינה", "לפי", "כבודו", "או", "שהיתה", "מלאכה", "שלו", "מרובה", "משל", "חבירו", "לכך", "נאמר", "והתעלמת"]

def words : List String := paragraph5 ++ paragraph6
def context18bp7 : List String := ["אמר", "רב", "יוסף", "מעיד", "למלך", "והתנן", "לא", "דן", "ולא", "דנין", "אותו", "לא", "מעיד", "ולא", "מעידין", "אותו", "אלא", "א\"ר", "זירא", "מעיד", "לבן", "מלך", "בן", "מלך", "הדיוט", "הוא"]
def context18bp8 : List String := ["אלא", "מעיד", "בפני", "המלך", "והא", "אין", "מושיבין", "מלך", "בסנהדרין", "משום", "יקרא", "דכהן", "גדול", "אתא", "ויתיב", "מקבלי", "ניהלי", "לסהדותיה", "קאי", "הוא", "ואזיל", "ומעיינינא", "ליה", "אנן", "בדיניה"]
def excused (cemetery dignity ownLoss : Bool) := cemetery || dignity || ownLoss
def hearing (royalParty ordinaryRank kingPresent kingJudges : Bool) :=
  !royalParty && (!ordinaryRank || kingPresent) && !kingJudges
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context18bp7.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rav-zera» then decide ((context18bp7.drop 17).take 2 = ["א\"ר", "זירא"]) else
  false

theorem textualCase (priest loss : Bool) :
    ((words.drop 8).take 8 = ["והתעלמת", "פעמים", "שאתה", "מתעלם", "ופעמים", "שאי", "אתה", "מתעלם"] ∧
     (words.drop 18).take 15 = ["כהן", "והוא", "בבית", "הקברות", "זקן", "ואינה", "לפי", "כבודו", "או", "שהיתה", "מלאכה", "שלו", "מרובה", "משל", "חבירו"]) ∧
    (excused priest true loss ≠ excused priest false loss ↔ priest = false ∧ loss = false) := by
  refine ⟨by decide, ?_⟩
  cases priest <;> cases loss <;> decide

theorem consequence (party present judges : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 3 = ["מעיד", "ומעידין", "אותו:"] ∧
     (words.drop 22).take 4 = ["זקן", "ואינה", "לפי", "כבודו"]) ∧
    (((context18bp7.drop 11).take 5 = ["לא", "מעיד", "ולא", "מעידין", "אותו"] ∧ (context18bp7.drop 22).take 4 = ["בן", "מלך", "הדיוט", "הוא"] ∧ (context18bp8.drop 9).take 6 = ["משום", "יקרא", "דכהן", "גדול", "אתא", "ויתיב"] ∧ (context18bp8.drop 18).take 7 = ["קאי", "הוא", "ואזיל", "ומעיינינא", "ליה", "אנן", "בדיניה"]) ∧ (hearing party true present judges = true ↔ party = false ∧ present = true ∧ judges = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases party <;> cases present <;> cases judges <;> decide

end Talmud.DignityAtTheHearing

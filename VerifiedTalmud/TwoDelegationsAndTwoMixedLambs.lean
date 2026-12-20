import VerifiedTalmud.Catalog
/-! 98b:1, 98b:10, 98b:13–14, 98b:15. For priests able to eat either offering model a shared eating interval as the shorter of two deadlines with common start. This can cut short the longer one, a consequence his parallel ruling accepts. Represent the two directions of prior authorization separately. No party acting for the other is precisely the case of silence in both directions. After each original member adds a partner, consider one new pair at its drawn animal. The flags indicate which existing registration is retained while the other joins it. Exactly one survives, and reversing ownership exchanges the roles. Identify one-way authorization by excluding both the independent case and the reciprocal arrangement that binds both to the first slaughter. -/
namespace Talmud.TwoDelegationsAndTwoMixedLambs
open Catalog

def paragraph1 : List String := ["והא", "קא", "מייתי", "קדשים", "לבית", "הפסול"]
def paragraph10 : List String := ["לא", "אמר", "להן", "ולא", "אמרו", "לו", "אין", "אחראין", "זה", "לזה"]
def paragraph13 : List String := ["שנים", "שנתערבו", "פסחיהן", "זה", "מושך", "לו", "אחד", "וזה", "מושך", "לו", "אחד", "זה", "ממנה", "עמו", "אחד", "מן", "השוק", "וזה", "ממנה", "עמו", "אחד", "מן", "השוק"]
def paragraph14 : List String := ["זה", "בא", "אצל", "זה", "וזה", "בא", "אצל", "זה", "וכך", "הם", "אומרים", "אם", "שלי", "הוא", "פסח", "זה", "ידיך", "משוכות", "משלך", "ונמנית", "על", "שלי", "ואם", "שלך", "הוא", "פסח", "זה", "ידי", "משוכות", "משלי", "ונמניתי", "על", "שלך:"]
def paragraph15 : List String := ["גמ׳", "תנו", "רבנן", "אמר", "להן", "ואמרו", "לו", "אוכל", "מן", "הראשון", "לא", "אמר", "להן", "ולא", "אמרו", "לו", "אינן", "אחראין", "זה", "לזה"]
def context98ap13 : List String := ["נתערב", "בבכורות", "ר\"ש", "אומר", "אם", "חבורות", "כהנים", "יאכלו:", "גמ׳"]
def context98bp2 : List String := ["רבי", "שמעון", "לטעמיה", "דאמר", "מביאין", "קדשים", "לבית", "הפסול", "דתנן", "אשם", "שנתערב", "בשלמים", "רבי", "שמעון", "אומר", "ישחטו", "בצפון", "ויאכלו", "כחומר", "שבהן"]
def context98bp5 : List String := ["מתני׳", "חבורה", "שאבד", "פסחה", "ואמרו", "לאחד", "צא", "ובקש", "ושחוט", "עלינו", "והלך", "ומצא", "ושחט", "והם", "לקחו", "ושחטו", "אם", "שלו", "נשחט", "ראשון", "הוא", "אוכל", "משלו", "והם", "אוכלין", "עמו", "משלו", "ואם", "שלהן", "נשחט", "ראשון", "הם", "אוכלין", "משלהן", "והוא", "אוכל", "משלו"]
def words : List String := paragraph1 ++ paragraph10 ++ paragraph13 ++ paragraph14 ++ paragraph15

def commonWindow (a b : Nat) := min a b
def responsible (agent group : Bool) := agent || group
def finalPair (owns : Bool) := (owns, !owns)
def joinsFirst (agent group : Bool) := agent && group

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context98ap13.drop 2).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem narrowerWindow (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context98bp2.drop 4).take 4 = ["מביאין", "קדשים", "לבית", "הפסול"] ∧
     (words.drop 0).take 6 = ["והא", "קא", "מייתי", "קדשים", "לבית", "הפסול"]) ∧
    (commonWindow a b < b ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  simp [commonWindow] <;> omega

theorem independent (a g : Bool) :
    ((context98bp5.drop 16).take 7 = ["אם", "שלו", "נשחט", "ראשון", "הוא", "אוכל", "משלו"] ∧
     (words.drop 6).take 10 = ["לא", "אמר", "להן", "ולא", "אמרו", "לו", "אין", "אחראין", "זה", "לזה"]) ∧
    (responsible a g = false ↔ a = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

theorem swap (own : Bool) :
    ((words.drop 27).take 6 = ["זה", "ממנה", "עמו", "אחד", "מן", "השוק"] ∧
     (words.drop 55).take 6 = ["ידיך", "משוכות", "משלך", "ונמנית", "על", "שלי"] ∧
     (words.drop 66).take 6 = ["ידי", "משוכות", "משלי", "ונמניתי", "על", "שלך:"]) ∧
    ((finalPair own).1 ≠ (finalPair own).2 ∧ finalPair (!own) = (finalPair own).swap) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

theorem reciprocity (a g : Bool) :
    ((words.drop 75).take 7 = ["אמר", "להן", "ואמרו", "לו", "אוכל", "מן", "הראשון"] ∧
     (words.drop 88).take 4 = ["אינן", "אחראין", "זה", "לזה"]) ∧
    ((responsible a g = true ∧ joinsFirst a g = false) ↔ a ≠ g) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

end Talmud.TwoDelegationsAndTwoMixedLambs

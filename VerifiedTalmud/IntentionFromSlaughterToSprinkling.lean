import VerifiedTalmud.Catalog
/-! 60a:5–7. Assume the competing first-expression rule for one service and independent significance for separate services. This is the proposed proof. Use false for slaughter and true for sprinkling. Vary whether intent can reach a different service in the proposed answer. -/
namespace Talmud.IntentionFromSlaughterToSprinkling
open Catalog

def paragraph5 : List String := ["אימא", "סיפא", "לשמו", "ושלא", "לשמו", "היכי", "דמי", "אי", "נימא", "בשתי", "עבודות", "היינו", "רישא", "אלא", "לאו", "בעבודה", "אחת", "ור'", "יוסי", "היא", "דאמר", "אף", "בגמר", "דבריו", "אדם", "נתפס"]
def paragraph6 : List String := ["לא", "לעולם", "בשתי", "עבודות", "ורישא", "דקאי", "בשחיטה", "וקא", "מחשב", "בשחיטה", "א\"נ", "קאי", "בזריקה", "וקא", "מחשב", "בזריקא"]
def paragraph7 : List String := ["סיפא", "דקאי", "בשחיטה", "וקחשיב", "בזריקה", "דאמר", "הריני", "שוחט", "את", "הפסח", "לשמו", "לזרוק", "דמו", "שלא", "לשמו", "וקמ\"ל", "דמחשבין", "מעבודה", "לעבודה", "והיינו", "בעיא", "דרב", "פפא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev laterCounts (yosei sameAct : Bool) := !sameAct || yosei
abbrev reaches (current intended transfer : Bool) := (current == intended) || transfer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 2 = ["ור'", "יוסי"]) else
  if p = «rav-pappa» then decide ((words.drop 63).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 13 = ["אלא", "לאו", "בעבודה", "אחת", "ור'", "יוסי", "היא", "דאמר", "אף", "בגמר", "דבריו", "אדם", "נתפס"]) ∧
    ((laterCounts true a ≠ laterCounts false a) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 31).take 5 = ["דקאי", "בשחיטה", "וקא", "מחשב", "בשחיטה"] ∧
     (words.drop 42).take 5 = ["סיפא", "דקאי", "בשחיטה", "וקחשיב", "בזריקה"] ∧
     (words.drop 61).take 4 = ["והיינו", "בעיא", "דרב", "פפא"]) ∧
    (reaches false false t = true ∧ reaches false true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IntentionFromSlaughterToSprinkling

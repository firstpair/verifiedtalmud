import VerifiedTalmud.Catalog
/-! 64a:1–3, 64a:4–5, 64a:6, 64a:11, 64a:16. Assign one stage to altar animals and the next to animals subject to firstborn law. An explicitly listed donkey exhausts the proposed additional type here. Use an ordinary beast for other animals and an eligible movable object for the further extension. Starting with a general term leaves a missing final generalization for the proposed three-part reading. Grant the practice of Rabbi Yishmael’s school. Count living as the second general term after the example, satisfying the structural condition. Under the proposed unrestricted extension, every representative is already reached. The extra words therefore need a distinct role. -/
namespace Talmud.ThreeClassesInTheft
open Catalog

def paragraph1 : List String := ["כשהוא", "אומר", "שה", "הרי", "שה", "אמור", "הא", "מה", "אני", "מקיים", "גניבה", "לרבות", "כל", "דבר"]
def paragraph2 : List String := ["יאמר", "שור", "שה", "וגניבה", "והכל", "בכלל", "אילו", "כך", "הייתי", "אומר", "מה", "הפרט", "מפורש", "דבר", "הקדוש", "בבכורה", "אף", "כל", "דבר", "הקדוש", "בבכורה"]
def paragraph3 : List String := ["מה", "יש", "לך", "להביא", "חמור", "כשהוא", "אומר", "חמור", "הרי", "חמור", "אמור", "הא", "מה", "אני", "מקיים", "גניבה", "לרבות", "כל", "דבר"]
def paragraph4 : List String := ["יאמר", "שור", "וחמור", "שה", "וגניבה", "והכל", "בכלל", "אילו", "כך", "הייתי", "אומר", "מה", "הפרט", "מפורש", "בעלי", "חיים", "אף", "כל", "ב\"ח"]
def paragraph5 : List String := ["מה", "יש", "לך", "להביא", "שאר", "בעלי", "חיים", "כשהוא", "אומר", "חיים", "הרי", "חיים", "אמור", "הא", "מה", "אני", "מקיים", "גניבה", "לרבות", "כל", "דבר"]
def paragraph6 : List String := ["אמר", "מר", "יאמר", "שור", "וגניבה", "מי", "כתיב", "שור", "וגניבה", "גניבה", "ושור", "הוא", "דכתיב"]
def paragraph11 : List String := ["והכי", "קא", "קשיא", "ליה", "אם", "המצא", "תמצא", "למה", "לי", "יאמר", "שור", "וגניבה", "וחיים", "והכל", "בכלל"]
def paragraph16 : List String := ["מה", "יש", "לך", "להביא", "שאר", "ב\"ח", "כשהוא", "אומר", "חיים", "הרי", "חיים", "אמור", "הא", "מה", "אני", "מקיים", "גניבה", "לרבות", "כל", "דבר", "אם", "המצא", "תמצא", "ל\"ל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph11 ++ paragraph16
def context63bp21 : List String := ["אילו", "כך", "הייתי", "אומר", "מה", "הפרט", "מפורש", "קרב", "לגבי", "מזבח", "אף", "כל", "קרב", "לגבי", "מזבח", "מה", "יש", "לך", "להביא", "שה"]
def context64ap9 : List String := ["אמר", "רבא", "תנא", "אחיים", "קא", "סמיך", "ליה", "וכלל", "ופרט", "וכלל", "קא\"ל"]
def context64ap10 : List String := ["והא", "לא", "דמי", "כללא", "בתרא", "לכללא", "קמא", "הא", "תנא", "דבי", "רבי", "ישמעאל", "הוא", "דכה\"ג", "דריש", "כללי", "ופרטי"]
inductive Kind where
  | sheep | donkey | beast | object
  deriving DecidableEq
def needed : Kind → Nat
 | .sheep => 1
 | .donkey => 2
 | .beast => 3
 | .object => 4
def reaches (stage : Nat) (k : Kind) := decide (needed k ≤ stage)
def broad (startsGeneral endsGeneral : Bool) := startsGeneral && endsGeneral
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context64ap9.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context64ap10.drop 8).take 4 = ["תנא", "דבי", "רבי", "ישמעאל"]) else
  false

theorem fromAltarToFirstborn  :
    ((words.drop 0).take 6 = ["כשהוא", "אומר", "שה", "הרי", "שה", "אמור"] ∧
     (words.drop 27).take 3 = ["דבר", "הקדוש", "בבכורה"] ∧
     (words.drop 40).take 6 = ["כשהוא", "אומר", "חמור", "הרי", "חמור", "אמור"]) ∧
    (((context63bp21.drop 7).take 3 = ["קרב", "לגבי", "מזבח"]) ∧ (reaches 1 .sheep = true ∧ reaches 1 .donkey = false ∧ reaches 2 .donkey = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem beyondAnimals  :
    ((words.drop 65).take 5 = ["מה", "הפרט", "מפורש", "בעלי", "חיים"] ∧
     (words.drop 80).take 6 = ["כשהוא", "אומר", "חיים", "הרי", "חיים", "אמור"]) ∧
    (reaches 3 .beast = true ∧ reaches 3 .object = false ∧ reaches 4 .object = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem wordOrder  :
    ((words.drop 103).take 4 = ["גניבה", "ושור", "הוא", "דכתיב"]) ∧
    (broad true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem secondGeneral  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 116).take 4 = ["יאמר", "שור", "וגניבה", "וחיים"]) ∧
    (broad true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem extraWords (k : Kind) :
    (inPassage «rava» = true ∧
     (words.drop 139).take 7 = ["לרבות", "כל", "דבר", "אם", "המצא", "תמצא", "ל\"ל"]) ∧
    (reaches 4 k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ThreeClassesInTheft

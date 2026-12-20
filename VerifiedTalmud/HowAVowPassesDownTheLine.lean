import VerifiedTalmud.Catalog
/-! 21a:6, 21a:7–8, 21a:9–10, 21a:11, 21a:12. Number the first speaker zero. An intermediate response exists precisely when the final index is at least two. Contrast direct reliance with reliance on the immediately preceding speaker. Both rules free every member when speaker zero is released. Use the literal last index. Across all actual members both models select only the released final speaker. The proposed loose usage of last is separate. Assume the baraita’s rule for those below the released member includes the released member. A later speaker after a noninitial release is precisely where the chain alone supplies freedom. Read the challenge with the reply specifying abstention from wine and refraining from cutting hair. Test whether the complete paired comparison is expressed. This is not a general requirement to mention both in any vow. -/
namespace Talmud.HowAVowPassesDownTheLine
open Catalog

def paragraph6 : List String := ["וליתני", "חד", "ולשמעינן", "כולהון", "איידי", "דקתני", "הותר", "הראשון", "הותרו", "כולן", "הותר", "האחרון", "האחרון", "מותר", "וכולן", "אסורין", "מכלל", "דאיכא", "אמצעי", "משום", "הכי", "קתני", "ואני", "ואני"]
def paragraph7 : List String := ["ת\"ש", "הותר", "הראשון", "הותרו", "כולן", "ראשון", "הוא", "דשרו", "הא", "אמצעי", "לא", "ש\"מ", "בקמא", "מתפסין"]
def paragraph8 : List String := ["אימא", "לך", "לעולם", "חד", "בחבריה", "מתפיס", "ואיידי", "דבעי", "מיתנא", "הותרו", "כולן", "דאי", "תנא", "אמצעי", "איכא", "ראשון", "דלא", "משתרי", "משום", "הכי", "קתני", "ראשון"]
def paragraph9 : List String := ["ת\"ש", "הותר", "האחרון", "האחרון", "מותר", "וכולן", "אסורין", "דלא", "איכא", "אחרינא", "בתריה", "אבל", "אמצעי", "דאיכא", "אחרינא", "בתריה", "משתרי", "ש\"מ", "חד", "בחבריה", "מתפיס"]
def paragraph10 : List String := ["לעולם", "אימא", "לך", "בקמא", "מיתפסין", "ומאי", "אחרון", "דקתני", "אמצעי", "ואיידי", "דתנא", "ראשון", "תנא", "אחרון"]
def paragraph11 : List String := ["ת\"ש", "דתניא", "בהדיא", "הותר", "הראשון", "הותרו", "כולן", "הותר", "האחרון", "האחרון", "מותר", "וכולן", "אסורין", "הותר", "אמצעי", "הימנו", "ולמטה", "מותר", "הימנו", "ולמעלה", "אסור", "שמע", "מינה", "חד", "בחבריה", "מתפיס", "שמע", "מינה:"]
def paragraph12 : List String := ["הריני", "נזיר", "ושמע", "חבירו", "ואמר", "פי", "כפיו", "ושערי", "כשערו", "וכו':", "משום", "דאמר", "פי", "כפיו", "ושערי", "כשערו", "הרי", "נזיר"]
def context21ap4 : List String := ["איבעיא", "להו", "חד", "בחבריה", "מיתפיס", "או", "דלמא", "בקמא", "מיתפסי", "למאי", "נפקא", "מינה", "לאתפוסי", "ומיזל", "אי", "אמרת", "חד", "בחבריה", "מתפיס", "מתפסין", "ואזלין", "לעולם", "ואי", "אמרת", "בקמא", "מתפסי", "טפי", "מכדי", "דבור", "לא", "מתפסין", "מאי"]
def context21bp1 : List String := ["ורמינהו", "ידי", "נזירה", "ורגלי", "נזירה", "לא", "אמר", "כלום", "ראשי", "נזירה", "כבדי", "נזירה", "ה\"ז", "נזיר", "זה", "הכלל", "דבר", "שהנשמה", "תלויה", "בו", "ה\"ז", "נזיר"]
def context21bp2 : List String := ["אמר", "רב", "יהודה", "דאמר", "הכי", "יעשה", "פי", "כפיו", "מיין", "ושערי", "כשערו", "מלגוז:"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def fromFirst (released speaker : Nat) := released = 0 ∨ released = speaker
def fromNeighbor (released speaker : Nat) := released ≤ speaker
def pledge (mouth hair : Bool) := mouth && hair

theorem minimum (last : Nat) :
    ((context21ap4.drop 2).take 7 = ["חד", "בחבריה", "מיתפיס", "או", "דלמא", "בקמא", "מיתפסי"] ∧
     (words.drop 16).take 8 = ["מכלל", "דאיכא", "אמצעי", "משום", "הכי", "קתני", "ואני", "ואני"]) ∧
    ((∃ middle : Nat, 0 < middle ∧ middle < last) ↔ 2 ≤ last) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨m,h,k⟩
    omega
  · intro h
    exact ⟨1, by decide, by omega⟩

theorem first (i : Nat) :
    ((words.drop 25).take 4 = ["הותר", "הראשון", "הותרו", "כולן"] ∧
     (words.drop 49).take 7 = ["דאי", "תנא", "אמצעי", "איכא", "ראשון", "דלא", "משתרי"]) ∧
    (fromFirst 0 i ∧ fromNeighbor 0 i) := by
  refine ⟨by decide, ?_⟩
  unfold fromFirst fromNeighbor
  omega

theorem lastSpeaker (i last : Nat) :
    ((words.drop 61).take 6 = ["הותר", "האחרון", "האחרון", "מותר", "וכולן", "אסורין"] ∧
     (words.drop 90).take 5 = ["ואיידי", "דתנא", "ראשון", "תנא", "אחרון"]) ∧
    (i ≤ last → (fromFirst last i ↔ i = last) ∧ (fromNeighbor last i ↔ i = last)) := by
  refine ⟨by decide, ?_⟩
  unfold fromFirst fromNeighbor
  omega

theorem middle (r i : Nat) :
    ((words.drop 108).take 8 = ["הותר", "אמצעי", "הימנו", "ולמטה", "מותר", "הימנו", "ולמעלה", "אסור"]) ∧
    (fromNeighbor r i ∧ ¬fromFirst r i ↔ 0 < r ∧ r < i) := by
  refine ⟨by decide, ?_⟩
  unfold fromFirst fromNeighbor
  omega

theorem body (m h : Bool) :
    ((context21bp1.drop 16).take 6 = ["דבר", "שהנשמה", "תלויה", "בו", "ה\"ז", "נזיר"] ∧
     (context21bp2.drop 5).take 7 = ["יעשה", "פי", "כפיו", "מיין", "ושערי", "כשערו", "מלגוז:"] ∧
     (words.drop 133).take 8 = ["משום", "דאמר", "פי", "כפיו", "ושערי", "כשערו", "הרי", "נזיר"]) ∧
    (pledge m h = false ↔ m = false ∨ h = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

end Talmud.HowAVowPassesDownTheLine

import VerifiedTalmud.Catalog
/-! 50a:12–13, 50a:14–15, 50a:16–17, 50a:18, 50a:19. Apply the same distinction to a betrothal agent and delivery of a divorce document. Whether place was commanded or merely reported matters precisely if the agent acted elsewhere. The possible reasons for insisting on place differ. In the first case hostile talk may hinder the match. In the second the concern is embarrassment. Either motive may be present without the other. For the listed vows or blemishes, distinguish the failure of conditional betrothal from loss of the contract payment following unqualified marriage. The trigger is the same discovery but the two stated consequences occupy different cases. Kiddushin foregrounds betrothal. Ketubot foregrounds the contract. Presenting one test before the other leaves their joint set of covered cases unchanged. Count whole perutot, rounding a sub-peruta amount down to zero. Both examples are one qualifying unit short. The continuation attributes later gifts to the earlier attempt, so the initial value is tested alone. -/
namespace Talmud.PlaceConditionsAndTheNatureOfAnInstruction
open Catalog

def paragraph12 : List String := ["מתני׳", "האומר", "לשלוחו", "צא", "וקדש", "לי", "אשה", "פלונית", "במקום", "פלוני", "והלך", "וקדשה", "במקום", "אחר", "אינה", "מקודשת", "הרי", "היא", "במקום", "פלוני", "וקדשה", "במקום", "אחר", "הרי", "זו", "מקודשת"]
def paragraph13 : List String := ["גמ׳", "ותנן", "נמי", "גבי", "גיטין", "האומר", "תנו", "גט", "זה", "לאשתי", "במקום", "פלוני", "ונתנו", "לה", "במקום", "אחר", "פסול", "הרי", "היא", "במקום", "פלוני", "ונתנו", "לה", "במקום", "אחר", "כשר"]
def paragraph14 : List String := ["וצריכא", "דאי", "אשמעינן", "גבי", "קידושין", "במקום", "דלקורבה", "קאתי", "בהאי", "אתרא", "רחמו", "לי", "ולא", "ממלי", "מילי", "עלוי", "בהאי", "אתרא", "סנו", "לי", "ממלי", "מילי", "עלוי", "אבל", "גבי", "גיטין", "דלרחוקה", "קאתי", "אימר", "לא", "איכפת", "ליה"]
def paragraph15 : List String := ["ואי", "אשמועינן", "גבי", "גירושין", "בהאי", "אתרא", "ניחא", "ליה", "דניבזי", "בהאי", "אתרא", "לא", "ניחא", "ליה", "אבל", "גבי", "קידושין", "אימא", "לא", "איכפת", "ליה", "צריכא"]
def paragraph16 : List String := ["מתני׳", "המקדש", "את", "האשה", "על", "מנת", "שאין", "עליה", "נדרים", "ונמצאו", "עליה", "נדרים", "אינה", "מקודשת", "כנסה", "סתם", "ונמצאו", "עליה", "נדרים", "תצא", "שלא", "בכתובה"]
def paragraph17 : List String := ["על", "מנת", "שאין", "עליה", "מומין", "ונמצאו", "בה", "מומין", "אינה", "מקודשת", "כנסה", "סתם", "ונמצאו", "בה", "מומין", "תצא", "שלא", "בכתובה", "שכל", "המומין", "הפוסלין", "בכהנים", "פוסלין", "בנשים"]
def paragraph18 : List String := ["גמ׳", "ותנן", "נמי", "גבי", "כתובות", "כי", "האי", "גוונא", "הכא", "קידושין", "איצטריכא", "ליה", "תנא", "כתובות", "אטו", "קידושין", "התם", "כתובות", "איצטריכא", "ליה", "תנא", "קידושין", "אטו", "כתובות"]
def paragraph19 : List String := ["מתני׳", "המקדש", "שתי", "נשים", "בשוה", "פרוטה", "או", "אשה", "אחת", "בפחות", "משוה", "פרוטה", "אף", "על", "פי", "ששלח", "סבלונות", "לאחר", "מכאן"]
def context50bp1 : List String := ["אינה", "מקודשת", "שמחמת", "קידושין", "הראשונים", "שלח", "וכן", "קטן", "שקידש"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19

def location (instruction same : Bool) := !instruction || same
def risk (reputation embarrassment divorce : Bool) :=
  if divorce then embarrassment else reputation
def failsCondition (explicit absent : Bool) := explicit && !absent
def losesContract (explicit absent : Bool) := !explicit && !absent
def enough (units persons : Nat) := persons ≤ units

theorem place (s : Bool) :
    ((words.drop 12).take 4 = ["במקום", "אחר", "אינה", "מקודשת"] ∧
     (words.drop 16).take 10 = ["הרי", "היא", "במקום", "פלוני", "וקדשה", "במקום", "אחר", "הרי", "זו", "מקודשת"] ∧
     (words.drop 40).take 3 = ["במקום", "אחר", "פסול"] ∧
     (words.drop 49).take 3 = ["במקום", "אחר", "כשר"]) ∧
    (location true s ≠ location false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem bothNeeded (r e : Bool) :
    ((words.drop 68).take 7 = ["בהאי", "אתרא", "סנו", "לי", "ממלי", "מילי", "עלוי"] ∧
     (words.drop 88).take 10 = ["בהאי", "אתרא", "ניחא", "ליה", "דניבזי", "בהאי", "אתרא", "לא", "ניחא", "ליה"]) ∧
    (risk r e true ≠ risk r e false ↔ r ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

theorem twoConsequences (e a : Bool) :
    ((words.drop 110).take 5 = ["על", "מנת", "שאין", "עליה", "נדרים"] ∧
     (words.drop 125).take 3 = ["תצא", "שלא", "בכתובה"] ∧
     (words.drop 128).take 5 = ["על", "מנת", "שאין", "עליה", "מומין"] ∧
     (words.drop 143).take 3 = ["תצא", "שלא", "בכתובה"]) ∧
    ((failsCondition e a || losesContract e a) = !a ∧ (failsCondition e a && losesContract e a) = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem twoTractates (e a : Bool) :
    ((words.drop 160).take 4 = ["הכא", "קידושין", "איצטריכא", "ליה"] ∧
     (words.drop 168).take 4 = ["התם", "כתובות", "איצטריכא", "ליה"]) ∧
    ((failsCondition e a || losesContract e a) = (losesContract e a || failsCondition e a)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem value (u p : Nat) :
    ((context50bp1.drop 0).take 6 = ["אינה", "מקודשת", "שמחמת", "קידושין", "הראשונים", "שלח"] ∧
     (words.drop 177).take 11 = ["המקדש", "שתי", "נשים", "בשוה", "פרוטה", "או", "אשה", "אחת", "בפחות", "משוה", "פרוטה"] ∧
     (words.drop 188).take 7 = ["אף", "על", "פי", "ששלח", "סבלונות", "לאחר", "מכאן"]) ∧
    (¬ enough 1 2 ∧ ¬ enough 0 1 ∧ (enough (u+1) (p+1) ↔ enough u p)) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

end Talmud.PlaceConditionsAndTheNatureOfAnInstruction

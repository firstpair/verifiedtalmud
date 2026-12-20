import VerifiedTalmud.Catalog
/-! 14a:16, 14a:17, 14a:18. In Rava’s conditional reading of Rabbi Shimon, take Rabbi Yehuda’s courtyard premise for the bowls of frankincense. Count walking segments and one possible hand movement. Unifying sanctity removes the hall segment. Collapse both walking segments and count the hand extension as one action. The reduction from the previous case is exactly the number of steps assigned to the opening. Under all the preceding assumptions, excluding the remaining hand movement leaves no part of conveyance in which this intention operates. -/
namespace Talmud.TheLastStepOfConveyance
open Catalog

def paragraph16 : List String := ["ואם", "תמצי", "לומר", "סבר", "קדושת", "היכל", "ואולם", "חדא", "היא", "אין", "מחשבה", "מועלת", "אלא", "מפתח", "אולם", "ולחוץ"]
def paragraph17 : List String := ["ואם", "תמצי", "לומר", "תוך", "הפתח", "כלפנים", "אין", "מחשבה", "מועלת", "אפילו", "פסיעה", "אחת", "אלא", "בכדי", "הושטת", "ידו"]
def paragraph18 : List String := ["ואם", "תמצי", "לומר", "סבר", "הולכה", "שלא", "ברגל", "לא", "שמה", "הולכה", "אין", "מחשבה", "מועלת", "כלל:"]
def context14ap14 : List String := ["אמר", "רבא", "אם", "תימצי", "לומר", "ר'", "שמעון", "סבר", "לה", "כבריה", "דאמר", "בין", "האולם", "ולמזבח", "צפון", "אין", "מחשבה", "מועלת", "בהולכת", "חטאות", "הפנימיות", "אלא", "מפתח", "אולם", "ולפנים"]
def context14ap15 : List String := ["ואם", "תמצי", "לומר", "סבר", "לה", "כרבי", "יהודה", "דאמר", "תוך", "עזרה", "מקדש", "אין", "מחשבה", "מועלת", "בהולכת", "סילוק", "בזיכין", "אלא", "מפתח", "היכל", "ולחוץ"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18

def reach (same doorway foot : Bool) (hall opening : Nat) :=
  (if same then 0 else hall) + (if doorway then 0 else opening) + (if foot then 0 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context14ap14.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((context14ap14.drop 6).take 1 = ["שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context14ap15.drop 5).take 2 = ["כרבי", "יהודה"]) else
  false

theorem oneSanctity (h d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context14ap15.drop 14).take 3 = ["בהולכת", "סילוק", "בזיכין"] ∧
     (words.drop 4).take 5 = ["קדושת", "היכל", "ואולם", "חדא", "היא"] ∧
     (words.drop 13).take 3 = ["מפתח", "אולם", "ולחוץ"]) ∧
    (reach false false false h d - reach true false false h d = h) := by
  refine ⟨by decide, ?_⟩
  simp [reach] <;> omega

theorem doorwayInside (h d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 3 = ["תוך", "הפתח", "כלפנים"] ∧
     (words.drop 28).take 4 = ["אלא", "בכדי", "הושטת", "ידו"]) ∧
    (reach true true false h d = 1 ∧ reach true false false h d = d + 1) := by
  refine ⟨by decide, ?_⟩
  simp [reach]

theorem requiringFootTravel (h d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 6 = ["הולכה", "שלא", "ברגל", "לא", "שמה", "הולכה"] ∧
     (words.drop 42).take 4 = ["אין", "מחשבה", "מועלת", "כלל:"]) ∧
    (reach true true true h d = 0 ∧ reach true true true h d < reach true true false h d) := by
  refine ⟨by decide, ?_⟩
  simp [reach]

end Talmud.TheLastStepOfConveyance

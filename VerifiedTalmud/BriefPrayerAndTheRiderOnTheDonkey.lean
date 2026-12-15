import VerifiedTalmud.Catalog
/-! 28b:14–15. The first flag says he walks in a place of danger, the second that he can still recite the full prayer. As the English explains, the brief prayer serves one who walks in danger and cannot complete the prayer. Step 0 is to dismount, 1 to turn the face toward the Temple, 2 to direct the heart toward the Holy of Holies. Each step applies only when the earlier one is impossible. -/
namespace Talmud.BriefPrayerAndTheRiderOnTheDonkey
open Catalog

def paragraph14 : List String := ["ר'", "יהושע", "אומר", "ההולך", "במקום", "סכנה", "מתפלל", "תפלה", "קצרה", "ואומר", "הושע", "ה'", "את", "עמך", "את", "שארית", "ישראל", "בכל", "פרשת", "העבור", "יהיו", "צרכיהם", "לפניך", "ברוך", "אתה", "ה'", "שומע", "תפלה"]
def paragraph15 : List String := ["היה", "רוכב", "על", "החמור", "ירד", "ויתפלל", "ואם", "אינו", "יכול", "לירד", "יחזיר", "את", "פניו", "ואם", "אינו", "יכול", "להחזיר", "את", "פניו", "יכוין", "את", "לבו", "כנגד", "בית", "קדשי", "הקדשים", "היה", "מהלך", "בספינה", "או", "באסדא", "יכוין", "את", "לבו", "כנגד", "בית", "קדשי", "הקדשים:"]

def words : List String := paragraph14 ++ paragraph15
abbrev briefPrayer (inDanger canComplete : Bool) : Bool := inDanger && !canComplete
abbrev prayerStep (canDismount canTurn : Bool) : Nat := if canDismount then 0 else if canTurn then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 6 = ["ההולך", "במקום", "סכנה", "מתפלל", "תפלה", "קצרה"]) ∧
    (briefPrayer true false = true ∧ briefPrayer false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 32).take 9 = ["ירד", "ויתפלל", "ואם", "אינו", "יכול", "לירד", "יחזיר", "את", "פניו"]) ∧
    (prayerStep false true + 1 = n → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [prayerStep] at h
  omega

end Talmud.BriefPrayerAndTheRiderOnTheDonkey

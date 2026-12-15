import VerifiedTalmud.Catalog
/-! 94a:12–15. Count kneading and baking batches separately for whole pairs. The two festival loaves use one pair. Count dough and oven molds first. Expansion prevents reuse of the dough mold for cooling. -/
namespace Talmud.KneadingAndBakingTheTwoBreadOfferings
open Catalog

def paragraph12 : List String := ["גמ׳", "מנא", "הני", "מילי", "דתנו", "רבנן", "(ויקרא", "כד,", "ה)", "שני", "עשרונים", "יהיה", "החלה", "האחת", "מלמד", "שנילושות", "אחת", "אחת"]
def paragraph13 : List String := ["מנין", "שאף", "שתי", "הלחם", "כך", "תלמוד", "לומר", "יהיה", "ומנין", "שאפייתן", "שתים", "שתים", "תלמוד", "לומר", "(ויקרא", "כד,", "ו)", "ושמת", "אותם", "יכול", "אף", "שתי", "הלחם", "כן", "תלמוד", "לומר", "אותם"]
def paragraph14 : List String := ["האי", "אותם", "הא", "אפיקתיה", "אם", "כן", "לימא", "קרא", "ושמתם", "מאי", "ושמת", "אותם", "שמעת", "מיניה", "תרתי:"]
def paragraph15 : List String := ["תנו", "רבנן", "ושמת", "אותם", "בדפוס", "שלשה", "דפוסין", "הם", "נותנה", "לדפוס", "ועדיין", "היא", "בצק", "וכמין", "דפוס", "היה", "לה", "בתנור", "וכשהוא", "רודה", "נותנה", "בדפוס", "כדי", "שלא", "תתקלקל", "ולהדרה", "לדפוס", "קמא", "כיון", "דאפי", "לה", "נפחה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev kneadings (pairs : Nat) := 2 * pairs
abbrev bakings (showbread : Bool) (pairs : Nat) := if showbread then pairs else 2 * pairs
abbrev molds (expanded : Bool) : Nat := if expanded then 3 else 2

theorem textualCase (p : Nat) :
    ((words.drop 14).take 4 = ["מלמד", "שנילושות", "אחת", "אחת"] ∧
     (words.drop 26).take 4 = ["ומנין", "שאפייתן", "שתים", "שתים"] ∧
     (words.drop 37).take 8 = ["יכול", "אף", "שתי", "הלחם", "כן", "תלמוד", "לומר", "אותם"]) ∧
    (kneadings p = 2 * bakings true p ∧ kneadings 1 = bakings false 1) := by
  refine ⟨by decide, ?_⟩
  simp [kneadings, bakings]

theorem consequence  :
    ((words.drop 65).take 3 = ["שלשה", "דפוסין", "הם"] ∧
     (words.drop 85).take 7 = ["ולהדרה", "לדפוס", "קמא", "כיון", "דאפי", "לה", "נפחה:"]) ∧
    (molds true = 3 ∧ molds true = molds false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KneadingAndBakingTheTwoBreadOfferings

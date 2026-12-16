import VerifiedTalmud.Catalog
/-! 9a:10–11. Once the single festival offering has been brought, the later days no longer function as opportunities to complete it. Number from the first festival day. The Eighth Day of Assembly is included but the rest of the month is excluded. -/
namespace Talmud.OneFestivalOfferingAndItsMakeupWindow
open Catalog

def paragraph10 : List String := ["ותנא", "מייתי", "לה", "מהכא", "דתניא", "(ויקרא", "כג,", "מא)", "וחגותם", "אותו", "חג", "לה'", "שבעת", "ימים", "יכול", "יהא", "חוגג", "והולך", "כל", "שבעה", "ת\"ל", "אותו", "אותו", "אתה", "חוגג", "ואי", "אתה", "חוגג", "כל", "שבעה", "אם", "כן", "למה", "נאמר", "שבעה", "לתשלומין"]
def paragraph11 : List String := ["ומנין", "שאם", "לא", "חג", "יו\"ט", "הראשון", "של", "חג", "שחוגג", "והולך", "את", "כל", "הרגל", "ויום", "טוב", "האחרון", "ת\"ל", "(ויקרא", "כג,", "מא)", "בחדש", "השביעי", "תחגו", "אותו", "אי", "בחדש", "השביעי", "יכול", "יהא", "חוגג", "והולך", "החדש", "כולו", "ת\"ל", "אותו", "אותו", "אתה", "חוגג", "ואי", "אתה", "חוגג", "חוצה", "לו"]

def words : List String := paragraph10 ++ paragraph11
abbrev makeup122 (day offered : Nat) := 1 < day ∧ day ≤ 8 ∧ offered = 0

theorem textualCase (d n : Nat) :
    ((words.drop 22).take 8 = ["אותו", "אתה", "חוגג", "ואי", "אתה", "חוגג", "כל", "שבעה"] ∧
     (words.drop 30).take 6 = ["אם", "כן", "למה", "נאמר", "שבעה", "לתשלומין"]) ∧
    (0 < n → ¬ makeup122 d n) := by
  refine ⟨by decide, ?_⟩
  unfold makeup122
  omega

theorem consequence (d : Nat) :
    ((words.drop 44).take 8 = ["שחוגג", "והולך", "את", "כל", "הרגל", "ויום", "טוב", "האחרון"] ∧
     (words.drop 71).take 8 = ["אותו", "אתה", "חוגג", "ואי", "אתה", "חוגג", "חוצה", "לו"]) ∧
    (makeup122 8 0 ∧ (8 < d → ¬ makeup122 d 0)) := by
  refine ⟨by decide, ?_⟩
  unfold makeup122
  omega

end Talmud.OneFestivalOfferingAndItsMakeupWindow

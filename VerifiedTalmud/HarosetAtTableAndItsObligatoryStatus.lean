import VerifiedTalmud.Catalog
/-! 114a:10. Count listed servings at this stage of the meal before the Temple qualification. Track only the disputed obligation. The dissent is attributed to Elazar ben Tzadok without choosing between numbered namesakes. -/
namespace Talmud.HarosetAtTableAndItsObligatoryStatus
open Catalog

def words : List String := ["מתני׳", "הביאו", "לפניו", "מטבל", "בחזרת", "עד", "שמגיע", "לפרפרת", "הפת", "הביאו", "לפניו", "מצה", "וחזרת", "וחרוסת", "ושני", "תבשילין", "אע\"פ", "שאין", "חרוסת", "מצוה", "ר\"א", "(בן)", "צדוק", "אומר", "מצוה", "ובמקדש", "היו", "מביאין", "לפניו", "גופו", "של", "פסח:", "גמ׳"]

inductive Food where | matza | lettuce | haroset | dish deriving DecidableEq
abbrev table := [Food.matza,.lettuce,.haroset,.dish,.dish]
abbrev obligatory (dissent : Bool) := if dissent then [Food.haroset] else []

theorem textualCase  :
    ((words.drop 11).take 5 = ["מצה", "וחזרת", "וחרוסת", "ושני", "תבשילין"]) ∧
    (table.count .dish = 2 * table.count .haroset ∧ table.count .haroset = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 16).take 9 = ["אע\"פ", "שאין", "חרוסת", "מצוה", "ר\"א", "(בן)", "צדוק", "אומר", "מצוה"]) ∧
    ((.haroset ∈ table ∧ .haroset ∉ obligatory d) ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HarosetAtTableAndItsObligatoryStatus

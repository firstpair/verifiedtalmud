import VerifiedTalmud.Catalog
/-! 84b:4–5. Sixty servants each carrying sixty purses; the product counts the purses (the sailors honoured Rabbi Elazar son of Rabbi Shimon, who is named only in the English). The flag records his claim that ours is greater than theirs; the number is the wealth of his wife’s family, taken here as at most the sailors’ gift. Modeling assumption only. -/
namespace Talmud.SixtySailorsAndSixtyPurses
open Catalog

def paragraph4 : List String := ["סליקו", "ואתו", "הנך", "[שיתין]", "ספונאי", "עיילו", "ליה", "שיתין", "עבדי", "כי", "נקיטי", "שיתין", "ארנקי", "ועבדו", "ליה", "שיתין", "מיני", "לפדא", "ואכיל", "להו"]
def paragraph5 : List String := ["יומא", "חד", "אמרה", "לה", "לברתה", "זילי", "בקי", "באבוך", "מאי", "קא", "עביד", "האידנא", "אתיא", "אמר", "לה", "זילי", "אמרי", "לאמך", "שלנו", "גדול", "משלהם", "קרי", "אנפשיה", "(משלי", "לא,", "יד)", "היתה", "כאניות", "סוחר", "ממרחק", "תביא", "לחמה", "אכל", "ושתי", "וברי", "נפק", "לבי", "מדרשא"]

def words : List String := paragraph4 ++ paragraph5
abbrev servants : Nat := 60
abbrev pursesEach : Nat := 60
abbrev better (oursGreater : Bool) (theirs : Nat) : Bool := oursGreater && decide (theirs ≤ servants * pursesEach)

theorem textualCase  :
    ((words.drop 5).take 8 = ["עיילו", "ליה", "שיתין", "עבדי", "כי", "נקיטי", "שיתין", "ארנקי"]) ∧
    (servants * pursesEach = 3600) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 38).take 3 = ["שלנו", "גדול", "משלהם"]) ∧
    (better true 3600 = true ∧ better false 0 = false ∧ better g 4000 = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SixtySailorsAndSixtyPurses

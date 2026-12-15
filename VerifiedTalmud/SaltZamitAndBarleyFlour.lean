import VerifiedTalmud.Catalog
/-! 36a:12. The flags mark salt and salt water. Over either one says: By Whose word all things came to be. The first flag marks benefit from eating, the second harm to the body. Since he benefits from it, he must bless, harmful or not. -/
namespace Talmud.SaltZamitAndBarleyFlour
open Catalog

def words : List String := ["ומי", "גרע", "ממלח", "וזמית", "דתנן", "על", "המלח", "ועל", "הזמית", "אומר", "שהכל", "נהיה", "בדברו", "אצטריך", "סד\"א", "מלח", "וזמית", "עביד", "אינש", "דשדי", "לפומיה", "אבל", "קמחא", "דשערי", "הואיל", "וקשה", "לקוקיאני", "לא", "לבריך", "עליה", "כלל", "קמ\"ל", "כיון", "דאית", "ליה", "הנאה", "מיניה", "בעי", "ברוכי:"]

abbrev shehakol (salt zamit : Bool) : Bool := salt || zamit
abbrev needsBlessing (benefit harmful : Bool) : Bool := benefit || !harmful

theorem textualCase (z : Bool) :
    ((words.drop 5).take 6 = ["על", "המלח", "ועל", "הזמית", "אומר", "שהכל"]) ∧
    (shehakol true z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (h : Bool) :
    ((words.drop 32).take 7 = ["כיון", "דאית", "ליה", "הנאה", "מיניה", "בעי", "ברוכי:"]) ∧
    (needsBlessing true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SaltZamitAndBarleyFlour

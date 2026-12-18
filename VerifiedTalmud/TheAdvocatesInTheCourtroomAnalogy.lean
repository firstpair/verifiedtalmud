import VerifiedTalmud.Catalog
/-! 32a:6. Use the final courtroom analogy alone. Take the two cases to differ only in the presence of advocates. This is a reading of the parable. Outside the judgment scene the conditional test imposes no requirement. Passing that test makes no prediction about recovery from illness. -/
namespace Talmud.TheAdvocatesInTheCourtroomAnalogy
open Catalog

def words : List String := ["ת\"ר", "מי", "שחלה", "ונטה", "למות", "אומרים", "לו", "התודה", "שכן", "כל", "המומתין", "מתודין", "אדם", "יוצא", "לשוק", "יהי", "דומה", "בעיניו", "כמי", "שנמסר", "לסרדיוט", "חש", "בראשו", "יהי", "דומה", "בעיניו", "כמי", "שנתנוהו", "בקולר", "עלה", "למטה", "ונפל", "יהי", "דומה", "בעיניו", "כמו", "שהעלוהו", "לגרדום", "לידון", "שכל", "העולה", "לגרדום", "לידון", "אם", "יש", "לו", "פרקליטין", "גדולים", "ניצול", "ואם", "לאו", "אינו", "ניצול"]

abbrev spared1719 (judged advocates : Bool) := !judged || advocates

theorem textualCase (a : Bool) :
    ((words.drop 43).take 10 = ["אם", "יש", "לו", "פרקליטין", "גדולים", "ניצול", "ואם", "לאו", "אינו", "ניצול"]) ∧
    (spared1719 true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (j : Bool) :
    ((words.drop 39).take 4 = ["שכל", "העולה", "לגרדום", "לידון"]) ∧
    (spared1719 j true ≠ spared1719 j false ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TheAdvocatesInTheCourtroomAnalogy

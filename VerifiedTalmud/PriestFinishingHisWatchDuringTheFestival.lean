import VerifiedTalmud.Catalog
/-! 17b:11–12. The first flag says his watch ended during the Festival itself, the second that the tanna of our mishna is followed. If it ended on the eve of the Festival, he should have shaved then, on either view. All watches share the Festival offerings, so for our tanna his watch has not really ended and he may not shave; the external baraita holds that his own watch has ended and permits it. -/
namespace Talmud.PriestFinishingHisWatchDuringTheFestival
open Catalog

def paragraph11 : List String := ["האי", "כהן", "היכי", "דמי", "אילימא", "דשלים", "משמרתו", "ערב", "הרגל", "איבעי", "ליה", "לגלוחי", "ערב", "הרגל"]
def paragraph12 : List String := ["לא", "צריכא", "דשלים", "משמרתו", "ברגל", "תנא", "דידן", "סבר", "כיון", "דתנן", "בשלשה", "פרקים", "בשנה", "היו", "כל", "המשמרות", "שוות", "באימורי", "הרגלים", "ובחילוק", "לחם", "הפנים", "כמאן", "דלא", "שלים", "משמרתו", "ברגל", "דמי", "ותנא", "ברא", "סבר", "אע\"ג", "דשייך", "בהנך", "משמרות", "משמרתיה", "מיהא", "שלימא", "ליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayShaveOnFestival (finishedDuringFestival ourTanna : Bool) : Bool := finishedDuringFestival && !ourTanna

theorem textualCase (t : Bool) :
    ((words.drop 9).take 5 = ["איבעי", "ליה", "לגלוחי", "ערב", "הרגל"]) ∧
    (mayShaveOnFestival false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 49).take 4 = ["משמרתיה", "מיהא", "שלימא", "ליה"]) ∧
    (mayShaveOnFestival true false = true ∧ mayShaveOnFestival true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestFinishingHisWatchDuringTheFestival

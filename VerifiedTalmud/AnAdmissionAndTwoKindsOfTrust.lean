import VerifiedTalmud.Catalog
import VerifiedTalmud.TrustworthyPeopleInJerusalem
/-! 120a:1. Rava and Rav Ketina are named at 119b:11. The interpretation continues with Isaiah 3:7. Read the first report as denying trustworthiness in business and the second as affirming it about Torah learning. Consider two alternatives to admitting no study at all. One can recite or claim to have forgotten. The latter is an available excuse even for someone who cannot recite. -/
namespace Talmud.AnAdmissionAndTwoKindsOfTrust
open Catalog

def words : List String := ["דברים", "שאין", "בני", "אדם", "עומדין", "עליהם", "אלא", "אם", "כן", "נכשלים", "בהן", "ישנן", "תחת", "ידיך", "קצין", "תהיה", "לנו", "(ישעיהו", "ג,", "ז)", "ישא", "ביום", "ההוא", "לאמר", "לא", "אהיה", "חובש", "וגו'", "אין", "ישא", "אלא", "לשון", "שבועה", "וכן", "הוא", "אומר", "לא", "תשא", "את", "שם", "ה'", "לא", "אהיה", "חובש", "לא", "אהיה", "מחובשי", "עצמן", "בבית", "המדרש", "ובביתי", "אין", "לחם", "ואין", "שמלה", "שאין", "בידי", "לא", "מקרא", "ולא", "משנה", "ולא", "גמרא", "וממאי", "דילמא", "שאני", "התם", "דאי", "אמר", "להו", "גמירנא", "אמרו", "ליה", "אימא", "לן", "הוה", "ליה", "למימר", "גמר", "ושכח", "מאי", "לא", "אהיה", "חובש", "כלל", "לא", "קשיא", "כאן", "בדברי", "תורה", "כאן", "במשא", "ומתן:"]

abbrev reports1729 := Talmud.TrustworthyPeopleInJerusalem.reports
abbrev alternative1729 (recite forgot : Bool) := recite || forgot
def inPassage (p : Person) : Bool := [«rava»,«rav-ketina»,«isaiah»].contains p

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 87).take 6 = ["כאן", "בדברי", "תורה", "כאן", "במשא", "ומתן:"]) ∧
    (reports1729 false true ∧ ¬reports1729 false false ∧ ¬reports1729 true true) := by
  refine ⟨by decide, ?_⟩
  simp [reports1729, Talmud.TrustworthyPeopleInJerusalem.reports]

theorem consequence (excuse : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 75).take 5 = ["הוה", "ליה", "למימר", "גמר", "ושכח"] ∧
     (words.drop 84).take 1 = ["כלל"]) ∧
    (alternative1729 false excuse = true ↔ excuse = true) := by
  refine ⟨by decide, ?_⟩
  cases excuse <;> decide

end Talmud.AnAdmissionAndTwoKindsOfTrust

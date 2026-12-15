import VerifiedTalmud.Catalog
/-! 64a:11–12. Use tight and loose as the two relative strengths in the aligned account. The first reading uses the sealed cover. Compare both halves within each reading, with false in the second position denoting cleaving to God. -/
namespace Talmud.TwoReadingsOfAttachment
open Catalog

def paragraph11 : List String := ["אתם", "בית", "ישראל", "אינן", "כן", "(במדבר", "כה,", "ה)", "הנצמדים", "לבעל", "פעור", "כצמיד", "פתיל", "(דברים", "ד,", "ד)", "ואתם", "הדבקים", "בה'", "אלהיכם", "כשתי", "תמרות", "הדבוקות", "זו", "בזו"]
def paragraph12 : List String := ["במתניתא", "תנא", "הנצמדים", "לבעל", "פעור", "כצמיד", "ע\"י", "אשה", "ואתם", "הדבקים", "בה'", "אלהיכם", "דבוקים", "ממש"]

def words : List String := paragraph11 ++ paragraph12
abbrev tight (baraita peor : Bool) := baraita != peor

theorem textualCase (b : Bool) :
    ((words.drop 8).take 5 = ["הנצמדים", "לבעל", "פעור", "כצמיד", "פתיל"] ∧
     (words.drop 27).take 6 = ["הנצמדים", "לבעל", "פעור", "כצמיד", "ע\"י", "אשה"]) ∧
    (tight b true = !tight (!b) true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 20).take 5 = ["כשתי", "תמרות", "הדבוקות", "זו", "בזו"] ∧
     (words.drop 33).take 6 = ["ואתם", "הדבקים", "בה'", "אלהיכם", "דבוקים", "ממש"]) ∧
    (tight b false = true ∧ tight b true = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoReadingsOfAttachment

import VerifiedTalmud.Catalog
/-! 59b:6–9. Compare direct addition before removal of the handful with oil on the remainder and a separate vessel. Assume oil cannot be gathered back. Assume removable material is gathered out. Track lasting disqualification independently of the initial prohibition. -/
namespace Talmud.RecoveringFrankincenseFromTheOffering
open Catalog

def paragraph6 : List String := ["נתן", "שמן", "על", "שיריה", "אינו", "עובר", "בלא", "תעשה", "נתן", "כלי", "על", "גבי", "כלי", "לא", "פסלה:"]
def paragraph7 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "ה,", "יא)", "לא", "ישים", "עליהן", "שמן", "ואם", "שם", "פסל"]
def paragraph8 : List String := ["יכול", "לא", "יתן", "עליה", "לבונה", "ואם", "נתן", "פסל", "תלמוד", "לומר", "כי", "חטאת", "יכול", "אף", "בשמן", "תלמוד", "לומר", "היא"]
def paragraph9 : List String := ["ומה", "ראית", "לפסול", "בשמן", "ולהכשיר", "בלבונה", "פוסל", "אני", "בשמן", "שאי", "אפשר", "ללקטו", "ומכשיר", "אני", "בלבונה", "שאפשר", "ללוקטה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev affected (prior direct : Bool) := prior && direct
abbrev disqualified (prior direct removable : Bool) := affected prior direct && !removable

theorem textualCase (p d : Bool) :
    ((words.drop 0).take 8 = ["נתן", "שמן", "על", "שיריה", "אינו", "עובר", "בלא", "תעשה"] ∧
     (words.drop 8).take 7 = ["נתן", "כלי", "על", "גבי", "כלי", "לא", "פסלה:"] ∧
     (words.drop 25).take 3 = ["ואם", "שם", "פסל"]) ∧
    (disqualified p d false = true ↔ p = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (p d : Bool) :
    ((words.drop 52).take 11 = ["פוסל", "אני", "בשמן", "שאי", "אפשר", "ללקטו", "ומכשיר", "אני", "בלבונה", "שאפשר", "ללוקטה"]) ∧
    ((disqualified p d false ≠ disqualified p d true) ↔ affected p d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.RecoveringFrankincenseFromTheOffering

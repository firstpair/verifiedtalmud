import VerifiedTalmud.Catalog
/-! 54b:8. Fix an otherwise qualifying animal in the pit case. The coordinate records inclusion by the owners clause alone. The base class includes wild and domestic animals. The additional wording brings in birds regardless of ownership. -/
namespace Talmud.OwnershipAndTheSinaiExtension
open Catalog

def words : List String := ["גמ׳", "לנפילת", "הבור", "(שמות", "כא,", "לד)", "כסף", "ישיב", "לבעליו", "כתיב", "כל", "דאית", "ליה", "בעלים", "כדאמרן", "להפרשת", "הר", "סיני", "(שמות", "יט,", "יג)", "אם", "בהמה", "אם", "איש", "לא", "יחיה", "וחיה", "בכלל", "בהמה", "הויא", "אם", "לרבות", "את", "העופות"]

abbrev scopeOfRules (owned bird includeBirds : Bool) := (owned, !bird || includeBirds)

theorem textualCase (o : Bool) :
    ((words.drop 6).take 9 = ["כסף", "ישיב", "לבעליו", "כתיב", "כל", "דאית", "ליה", "בעלים", "כדאמרן"]) ∧
    ((scopeOfRules o true true).1 = (scopeOfRules o false true).1 ∧ (scopeOfRules o true true).1 = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o b : Bool) :
    ((words.drop 27).take 8 = ["וחיה", "בכלל", "בהמה", "הויא", "אם", "לרבות", "את", "העופות"]) ∧
    ((scopeOfRules o b true).2 ≠ (scopeOfRules o b false).2 ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

end Talmud.OwnershipAndTheSinaiExtension

import VerifiedTalmud.Catalog
/-! 94a:16. Assume service continues at borrowing. The two stated timings are earlier commencement and simultaneous commencement. Test coverage by the cases of the cow dying in this paragraph. A false result means the combination falls outside this list. -/
namespace Talmud.OwnerServiceAtTheTimeOfBorrowing
open Catalog

def words : List String := ["מתני׳", "השואל", "את", "הפרה", "ושאל", "בעליה", "עמה", "או", "שכר", "בעליה", "עמה", "שאל", "הבעלים", "או", "שכרן", "ואחר", "כך", "שאל", "את", "הפרה", "ומתה", "פטור", "שנאמר", "(שמות", "כב,", "יד)", "אם", "בעליו", "עמו", "לא", "ישלם"]

abbrev exempt (hired earlier simultaneous : Bool) := decide ((hired,true) ∈ [(false,simultaneous),(true,simultaneous),(false,earlier),(true,earlier)])

theorem textualCase (e s : Bool) :
    ((words.drop 4).take 7 = ["ושאל", "בעליה", "עמה", "או", "שכר", "בעליה", "עמה"] ∧
     (words.drop 11).take 11 = ["שאל", "הבעלים", "או", "שכרן", "ואחר", "כך", "שאל", "את", "הפרה", "ומתה", "פטור"]) ∧
    (exempt true e s = exempt false e s) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (h e s : Bool) :
    ((words.drop 26).take 5 = ["אם", "בעליו", "עמו", "לא", "ישלם"]) ∧
    (exempt h e s = true ↔ e = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> cases s <;> decide

end Talmud.OwnerServiceAtTheTimeOfBorrowing

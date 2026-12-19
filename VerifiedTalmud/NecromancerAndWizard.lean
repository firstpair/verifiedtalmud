import VerifiedTalmud.Catalog
/-! 65a:1–2. The flag says whether the one who asks. A warning. -/
namespace Talmud.NecromancerAndWizard
open Catalog

def paragraph1 : List String := ["מתני׳", "בעל", "אוב", "זה", "פיתום", "המדבר", "משחיו", "וידעוני", "זה", "המדבר", "בפיו", "הרי", "אלו", "בסקילה", "והנשאל", "בהם", "באזהרה:"]
def paragraph2 : List String := ["גמ׳", "מאי", "שנא", "הכא", "דקתני", "בעל", "אוב", "וידעוני", "ומאי", "שנא", "גבי", "כריתות", "דקתני", "בעל", "אוב", "ושייריה", "לידעוני"]

def words : List String := paragraph1 ++ paragraph2
abbrev stoned4351 (asker : Bool) : Bool := !asker

theorem textualCase  :
    ((words.drop 11).take 3 = ["הרי", "אלו", "בסקילה"]) ∧
    (stoned4351 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["והנשאל", "בהם", "באזהרה:"]) ∧
    (stoned4351 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NecromancerAndWizard

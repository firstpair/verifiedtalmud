import VerifiedTalmud.Catalog
/-! 57a:4–5. At first the hides were shared each evening and the strong seized them; the enactment shared them from Shabbat eve to Shabbat eve, a week, so all the watches took together. They consecrated the hides to Heaven; the flags mark seizure by force and the owners’ act. -/
namespace Talmud.HidesConsecratedToHeaven
open Catalog

def paragraph4 : List String := ["ת\"ר", "בראשונה", "היו", "מניחין", "עורות", "קדשים", "בלשכת", "בית", "הפרוה", "לערב", "היו", "מחלקין", "אותן", "לאנשי", "בית", "אב", "והיו", "בעלי", "זרועות", "נוטלין", "אותן", "בזרוע", "התקינו", "שיהיו", "מחלקין", "אותן", "מערב", "שבת", "לע\"ש", "דאתיין", "כולהו", "משמרות", "ושקלן", "בהדדי"]
def paragraph5 : List String := ["ועדיין", "היו", "גדולי", "כהונה", "נוטלין", "אותן", "בזרוע", "עמדו", "בעלים", "והקדישום", "לשמים"]

def words : List String := paragraph4 ++ paragraph5
abbrev intervalDays (enacted : Bool) : Nat := if enacted then 7 else 1
abbrev consecrate (takenByForce ownersAct : Bool) : Bool := takenByForce && ownersAct

theorem textualCase  :
    ((words.drop 22).take 6 = ["התקינו", "שיהיו", "מחלקין", "אותן", "מערב", "שבת"]) ∧
    (intervalDays true = 7 ∧ intervalDays false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 41).take 4 = ["עמדו", "בעלים", "והקדישום", "לשמים"]) ∧
    (consecrate true true = true ∧ consecrate false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HidesConsecratedToHeaven

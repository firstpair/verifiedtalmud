import VerifiedTalmud.Catalog
/-! 67b:6–7. Only an Ammonite man is barred, not an Ammonite woman, so her lineage carries no flaw. The flags mark Ammonite lineage and a male. A son follows his Ammonite father and is barred; a daughter follows her Egyptian mother. -/
namespace Talmud.AmmoniteWhoMarriedAnEgyptian
open Catalog

def paragraph6 : List String := ["נתגיירו", "הלך", "אחר", "הפגום", "שבשניהם", "במאי", "אילימא", "במצרי", "שנשא", "עמונית", "מאי", "פגום", "איכא", "עמוני", "ולא", "עמונית"]
def paragraph7 : List String := ["אלא", "בעמוני", "שנשא", "מצרית", "ואי", "זכר", "הוי", "האי", "שדיא", "אבתריה", "דידיה", "ואם", "נקבה", "הויא", "שדיא", "אבתרה", "דידה"]

def words : List String := paragraph6 ++ paragraph7
abbrev barred (ammonite male : Bool) := ammonite && male
abbrev childAmmonite (fatherAmmonite childMale : Bool) := fatherAmmonite && childMale

theorem textualCase (m : Bool) :
    ((words.drop 13).take 3 = ["עמוני", "ולא", "עמונית"]) ∧
    (barred true false = false ∧ barred false m = false ∧ barred true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 20).take 13 = ["ואי", "זכר", "הוי", "האי", "שדיא", "אבתריה", "דידיה", "ואם", "נקבה", "הויא", "שדיא", "אבתרה", "דידה"]) ∧
    (barred (childAmmonite true true) true = true ∧ childAmmonite true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmmoniteWhoMarriedAnEgyptian

import VerifiedTalmud.Catalog
/-! 112b:14. The flags say whether it is under a year, sleeping at the feet and without a hand placed on it. No concern; likewise if it sleeps by the head. -/
namespace Talmud.BabyInTheBed
open Catalog

def words : List String := ["ת\"ר", "המשמש", "מטתו", "על", "מטה", "שתינוק", "ישן", "עליה", "אותו", "תינוק", "נכפה", "ולא", "אמרן", "אלא", "דלא", "הוי", "בר", "שתא", "אבל", "הוי", "בר", "שתא", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דגני", "להדי", "כרעיה", "אבל", "גני", "להדי", "רישיה", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דלא", "מנח", "ידיה", "עילויה", "אבל", "מנח", "ידיה", "עילויה", "לית", "לן", "בה"]

abbrev harmed2550 (underYear atFeet noHand : Bool) : Bool := underYear && atFeet && noHand

theorem textualCase  :
    ((words.drop 11).take 7 = ["ולא", "אמרן", "אלא", "דלא", "הוי", "בר", "שתא"]) ∧
    (harmed2550 true true true = true ∧ harmed2550 false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 7 = ["אבל", "מנח", "ידיה", "עילויה", "לית", "לן", "בה"]) ∧
    (harmed2550 true true false = false ∧ harmed2550 true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabyInTheBed

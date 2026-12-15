import VerifiedTalmud.Catalog
/-! 11a:1–4. Compare the predicted absence of susceptibility without vessel sanctification to the reported disqualification. Leave the explanation of the mortar open. For dedicated ingredients the first coordinate records misuse and the second susceptibility to same-day immersion contact. -/
namespace Talmud.ValueSanctityAndTheServiceVessel
open Catalog

def paragraph1 : List String := ["דקדושת", "דמים", "הוא"]
def paragraph2 : List String := ["אלא", "מעתה", "לא", "תפסל", "בטבול", "יום", "אלמה", "תניא", "נתנה", "במכתשת", "נפסלת", "בטבול", "יום"]
def paragraph3 : List String := ["וכי", "תימא", "כל", "קדושת", "דמים", "מיפסלי", "בטבול", "יום", "והתנן", "המנחות", "מועלין", "בהן", "משהוקדשו", "קדשו", "בכלי", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה"]
def paragraph4 : List String := ["קדשו", "בכלי", "אין", "לא", "קדשו", "בכלי", "לא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev susceptible (dedicated vessel : Bool) := dedicated && vessel
abbrev profiles (vessel : Bool) := (true, susceptible true vessel)

theorem textualCase  :
    ((words.drop 0).take 3 = ["דקדושת", "דמים", "הוא"] ∧
     (words.drop 11).take 5 = ["נתנה", "במכתשת", "נפסלת", "בטבול", "יום"]) ∧
    (susceptible true false ≠ true ∧ susceptible true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    ((words.drop 25).take 4 = ["המנחות", "מועלין", "בהן", "משהוקדשו"] ∧
     (words.drop 38).take 7 = ["קדשו", "בכלי", "אין", "לא", "קדשו", "בכלי", "לא"]) ∧
    (profiles v = (true,false) ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ValueSanctityAndTheServiceVessel

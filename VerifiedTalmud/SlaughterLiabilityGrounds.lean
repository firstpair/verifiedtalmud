import VerifiedTalmud.Catalog
/-! 75a:6–7. Code dyeing as zero and taking life as one. Each sage is recorded with the single ground this paragraph gives him. The flags mark a result that is inevitable and one the actor would rather avoid. The reply holds that the trapper prefers the creature alive, so its death is unwelcome to him. -/
namespace Talmud.SlaughterLiabilityGrounds
open Catalog

def paragraph6 : List String := ["רבא", "אמר", "אפילו", "תימא", "שפצעו", "חי", "מתעסק", "הוא", "אצל", "נטילת", "נשמה", "והא", "אביי", "ורבא", "דאמרי", "תרווייהו", "מודה", "ר\"ש", "בפסיק", "רישא", "ולא", "ימות", "שאני", "הכא", "דכמה", "דאית", "ביה", "נשמה", "טפי", "ניחא", "ליה", "כי", "היכי", "דליציל", "ציבעיה:"]
def paragraph7 : List String := ["השוחטו:", "שוחט", "משום", "מאי", "חייב", "רב", "אמר", "משום", "צובע", "ושמואל", "אמר", "משום", "נטילת", "נשמה"]

def words : List String := paragraph6 ++ paragraph7
abbrev ground (p : Person) : Option Nat := if p = «rav» then some 0 else if p = «shmuel-(amora)» then some 1 else none
abbrev exempt (inevitable unwelcome : Bool) := !inevitable || unwelcome

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  if p = «rav» then decide ((words.drop 40).take 4 = ["רב", "אמר", "משום", "צובע"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 44).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 9 = ["רב", "אמר", "משום", "צובע", "ושמואל", "אמר", "משום", "נטילת", "נשמה"]) ∧
    (ground «rav» = some 0 ∧ ground «shmuel-(amora)» = some 1 ∧ ground «rav» ≠ ground «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 7 = ["דכמה", "דאית", "ביה", "נשמה", "טפי", "ניחא", "ליה"]) ∧
    (exempt true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SlaughterLiabilityGrounds

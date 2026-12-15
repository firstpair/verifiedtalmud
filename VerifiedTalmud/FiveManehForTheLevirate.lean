import VerifiedTalmud.Catalog
/-! 35b:1. Five maneh, a maneh being one hundred dinars: five hundred. The first flag marks that the property was appraised, the second that the document is a levirate deed. Rav Ashi says it was a levirate document, so she collects the rest. -/
namespace Talmud.FiveManehForTheLevirate
open Catalog

def words : List String := ["ושמנום", "בחמשה", "מנה", "לכשתבא", "לידכם", "הגבוה", "את", "השאר", "אמר", "רב", "אשי", "ההוא", "גט", "יבמין", "הוה:"]

abbrev dinars (maneh : Nat) : Nat := 100 * maneh
abbrev collectsRest (appraised levirate : Bool) : Bool := appraised && levirate

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["ושמנום", "בחמשה", "מנה"]) ∧
    (m = 5 → dinars m = 500) := by
  refine ⟨by decide, ?_⟩
  unfold dinars
  omega

theorem consequence (a l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 3 = ["ההוא", "גט", "יבמין"]) ∧
    (collectsRest a l = true ↔ a = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.FiveManehForTheLevirate

import VerifiedTalmud.Catalog
/-! 94b:15–17. The first flag marks a time after the ordinance for penitents, the second that the stolen item still exists. Before the ordinance the robber returns what he took; Rav Ḥisda explains that unclaimed money goes to public pits, ditches and caves. Rav Naḥman limits the ordinance to an item that no longer exists, so both baraitot can speak of the time after it. -/
namespace Talmud.ReturningTheRobbersGains
open Catalog

def paragraph15 : List String := ["אמרי", "מחזירין", "ואין", "מקבלין", "מהם", "ואלא", "למה", "מחזירין", "לצאת", "ידי", "שמים", "אי", "הכי", "אמאי", "תשובתן", "קשה"]
def paragraph16 : List String := ["ועוד", "אימא", "סיפא", "ושאין", "מכירין", "יעשה", "בהן", "צרכי", "ציבור", "ואמר", "רב", "חסדא", "בורות", "שיחין", "ומערות", "אלא", "לא", "קשיא", "כאן", "קודם", "תקנה", "כאן", "לאחר", "תקנה"]
def paragraph17 : List String := ["והשתא", "דאמר", "רב", "נחמן", "בשאין", "גזילה", "קיימת", "אפילו", "תימא", "אידי", "ואידי", "לאחר", "תקנה", "ולא", "קשיא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev mustReturn (afterOrdinance stillExists : Bool) : Bool := !afterOrdinance || stillExists

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 25).take 3 = ["ואמר", "רב", "חסדא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 41).take 3 = ["דאמר", "רב", "נחמן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 34).take 6 = ["כאן", "קודם", "תקנה", "כאן", "לאחר", "תקנה"]) ∧
    (mustReturn false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 44).take 9 = ["בשאין", "גזילה", "קיימת", "אפילו", "תימא", "אידי", "ואידי", "לאחר", "תקנה"]) ∧
    (mustReturn true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ReturningTheRobbersGains

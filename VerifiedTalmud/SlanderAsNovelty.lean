import VerifiedTalmud.Catalog
/-! 45a:4–5. Value 1 is stoning and 2 is strangulation. The ordinary case is a woman who entered the canopy and was not yet with her husband. A true flag marks a woman whose body changed, that is, who came of age. He raises this as a possibility. -/
namespace Talmud.SlanderAsNovelty
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "מוציא", "שם", "רע", "קאמרת", "שאני", "מוציא", "שם", "רע", "דחידוש", "הוא", "דהא", "נכנסה", "לחופה", "ולא", "נבעלה", "בעלמא", "וזינתה", "בחנק", "ואילו", "מוציא", "שם", "רע", "בסקילה"]
def paragraph5 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרבא", "דלמא", "כי", "חדית", "רחמנא", "היכא", "דלא", "אישתני", "גופא", "אבל", "היכא", "דאישתני", "גופא", "לא", "חדית", "רחמנא"]

def words : List String := paragraph4 ++ paragraph5
abbrev penalty (slanderCase : Bool) : Nat := if slanderCase then 1 else 2
abbrev noveltyApplies (bodyChanged : Bool) := !bodyChanged

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מוציא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 27).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 17).take 8 = ["בעלמא", "וזינתה", "בחנק", "ואילו", "מוציא", "שם", "רע", "בסקילה"]) ∧
    (penalty true = 1 ∧ penalty false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 42).take 6 = ["היכא", "דאישתני", "גופא", "לא", "חדית", "רחמנא"]) ∧
    (noveltyApplies b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SlanderAsNovelty

import VerifiedTalmud.Catalog
/-! 29b:7–8. Assume the delegations are otherwise valid. Both accounts require the husband to be alive. Mar bar Rav Ashi grounds the later agents’ authority directly in him. Hold the first agent’s status fixed and consider the common ground of the two accounts. -/
namespace Talmud.AshiDelegationSurvival
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "שליח", "בא\"י", "עושה", "כמה", "שלוחין", "אמר", "רב", "אשי", "אם", "מת", "ראשון", "בטלו", "כולן"]
def paragraph8 : List String := ["אמר", "מר", "בר", "רב", "אשי", "הא", "דאבא", "דקטנותא", "היא", "אילו", "מת", "בעל", "מידי", "מששא", "אית", "בהו", "כולהו", "מכח", "מאן", "קאתו", "מכח", "דבעל", "קאתו", "איתיה", "לבעל", "איתנהו", "לכולהו", "ליתיה", "לבעל", "ליתנהו", "לכולהו"]

def words : List String := paragraph7 ++ paragraph8
abbrev live (p : Person) (husband first : Bool) := husband && (decide (p = «mar-b-rav-ashi») || first)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rav-ashi» then decide ((words.drop 9).take 1 = ["אשי"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 16).take 1 = ["מר"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 7).take 8 = ["אמר", "רב", "אשי", "אם", "מת", "ראשון", "בטלו", "כולן"] ∧
     (words.drop 31).take 7 = ["כולהו", "מכח", "מאן", "קאתו", "מכח", "דבעל", "קאתו"]) ∧
    (live «rav-ashi» h f ≠ live «mar-b-rav-ashi» h f ↔ h = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (h f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 38).take 8 = ["איתיה", "לבעל", "איתנהו", "לכולהו", "ליתיה", "לבעל", "ליתנהו", "לכולהו"]) ∧
    ((live «rav-ashi» h f = false ∧ live «mar-b-rav-ashi» h f = false) ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.AshiDelegationSurvival

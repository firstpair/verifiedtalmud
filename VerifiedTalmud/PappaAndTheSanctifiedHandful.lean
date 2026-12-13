import VerifiedTalmud.Catalog
/-! 83b:16. Restrict the comparison to handfuls sanctified in a vessel. Rav Pappa attributes descent to the baraita and retention to the mishnah. The decision in this case identifies the source among the two. Two extensions agreeing on the sanctified handfuls can disagree everywhere else. The stated example distinguishes the authorities without specifying a rule for all offerings. -/
namespace Talmud.PappaAndTheSanctifiedHandful
open Catalog

def words : List String := ["מאי", "איכא", "בין", "הני", "תנאי", "להני", "תנאי", "דמתניתין", "אמר", "רב", "פפא", "קמצים", "שקדשו", "בכלי", "איכא", "בינייהו", "לתנאי", "דידן", "לא", "ירדו", "לתנאי", "דמתניתא", "ירדו"]

def remove (other sanctified : Bool) := other && sanctified

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 9).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 5 = ["קמצים", "שקדשו", "בכלי", "איכא", "בינייהו"] ∧
     (words.drop 16).take 7 = ["לתנאי", "דידן", "לא", "ירדו", "לתנאי", "דמתניתא", "ירדו"]) ∧
    (remove a true = remove b true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 8 = ["מאי", "איכא", "בין", "הני", "תנאי", "להני", "תנאי", "דמתניתין"] ∧
     (words.drop 8).take 6 = ["אמר", "רב", "פפא", "קמצים", "שקדשו", "בכלי"]) ∧
    (∃ f g : Bool → Bool → Bool, (∀ a, f a true = remove a true ∧ g a true = remove a true) ∧ (∀ a, f a false ≠ g a false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun a b => a && b, fun a b => a || !b, by intro a; cases a <;> decide, by intro a; cases a <;> decide⟩

end Talmud.PappaAndTheSanctifiedHandful

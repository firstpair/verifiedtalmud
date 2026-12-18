import VerifiedTalmud.Catalog
/-! 14a:3. The catalog names identify schools. Distinguish the wooden pot ladle from the pestle and allow a greater departure from ordinary practice for spices. Compare the permitted pestles for each school. The flask and pot ladle are separate implements. -/
namespace Talmud.FestivalPoundingByIngredient
open Catalog

def words : List String := ["מתני׳", "בית", "שמאי", "אומרים", "תבלין", "נדוכין", "במדוך", "של", "עץ", "והמלח", "בפך", "ובעץ", "הפרור", "ובית", "הלל", "אומרים", "תבלין", "נדוכין", "כדרכן", "במדוך", "של", "אבן", "והמלח", "במדוך", "של", "עץ:"]

abbrev wood2127 (hillel salt : Bool) := hillel || !salt
abbrev stone2127 (hillel salt : Bool) := hillel && !salt

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 1).take 2 = ["בית", "שמאי"]) else
  if p = «hillel» then decide ((words.drop 13).take 2 = ["ובית", "הלל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 4).take 9 = ["תבלין", "נדוכין", "במדוך", "של", "עץ", "והמלח", "בפך", "ובעץ", "הפרור"] ∧
     (words.drop 22).take 4 = ["והמלח", "במדוך", "של", "עץ:"]) ∧
    (wood2127 true s ≠ wood2127 false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h s : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 13).take 13 = ["ובית", "הלל", "אומרים", "תבלין", "נדוכין", "כדרכן", "במדוך", "של", "אבן", "והמלח", "במדוך", "של", "עץ:"]) ∧
    ((wood2127 h s = true ∧ stone2127 h s = false) ↔ h = s) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.FestivalPoundingByIngredient

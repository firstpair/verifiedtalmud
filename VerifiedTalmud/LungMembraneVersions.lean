import VerifiedTalmud.Catalog
/-! 46a:12. The first flag selects the version of the tradition. The other flags record perforation of the upper and lower membranes. They differ exactly when one membrane is perforated and the other is not. -/
namespace Talmud.LungMembraneVersions
open Catalog

def words : List String := ["הריאה", "שניקבה:", "רב", "ושמואל", "ורב", "אסי", "דאמרי", "קרמא", "עילאה", "ואמרי", "לה", "קרמא", "תתאה", "אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "וסימניך", "כיתונא", "דורדא", "דמנחא", "ביה", "ריאה"]

abbrev decisive (upperVersion upper lower : Bool) := if upperVersion then upper else lower

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["ושמואל"]) else
  if p = «rav-assi» then decide ((words.drop 4).take 2 = ["ורב", "אסי"]) else
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 15).take 3 = ["יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 1 = ["נחמן"]) else
  false

theorem textualCase (u l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 2 = ["קרמא", "עילאה"]) ∧
    (decisive true u l = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

theorem consequence (a u l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 4 = ["ואמרי", "לה", "קרמא", "תתאה"]) ∧
    (decisive a u l ≠ decisive (!a) u l ↔ u ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> cases l <;> decide

end Talmud.LungMembraneVersions

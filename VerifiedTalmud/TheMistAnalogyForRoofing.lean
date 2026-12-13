import VerifiedTalmud.Catalog
/-! 11b:14. Reish Lakish’s analogy transfers two conditions to the roofing. Under the stated test failure has two possible grounds, susceptibility to impurity or lack of growth from the earth. Testing growth from the earth alone would add exactly the materials that grow from the earth but are susceptible to impurity. -/
namespace Talmud.TheMistAnalogyForRoofing
open Catalog

def words : List String := ["זה", "הכלל", "כל", "דבר", "שמקבל", "טומאה", "כו':", "מה\"מ", "אמר", "ריש", "לקיש", "אמר", "קרא", "(בראשית", "ב,", "ו)", "ואד", "יעלה", "מן", "הארץ", "מה", "אד", "דבר", "שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ", "אף", "סוכה", "דבר", "שאין", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"]

def eligible (susceptible grewFromEarth : Bool) := !susceptible && grewFromEarth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 9 = ["מה", "אד", "דבר", "שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"] ∧
     (words.drop 29).take 9 = ["אף", "סוכה", "דבר", "שאין", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"]) ∧
    (eligible s g = false ↔ s = true ∨ g = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence (s g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 6 = ["שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"] ∧
     (words.drop 32).take 6 = ["שאין", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"]) ∧
    (eligible s g ≠ g ↔ g = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.TheMistAnalogyForRoofing

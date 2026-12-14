import VerifiedTalmud.Catalog
/-! 32a:15. Order these two citations by chapter number alone. Shmuel’s citation occurs first in the discussion. Restrict the attribution table to the two prooftexts quoted here. -/
namespace Talmud.AbrahamExplanatoryVerses
open Catalog

def words : List String := ["ושמואל", "אמר", "מפני", "שהפריז", "על", "מדותיו", "של", "הקב\"ה", "שנאמר", "במה", "אדע", "כי", "אירשנה", "(בראשית", "טו,", "ח)", "ורבי", "יוחנן", "אמר", "שהפריש", "בני", "אדם", "מלהכנס", "תחת", "כנפי", "השכינה", "שנאמר", "תן", "לי", "הנפש", "והרכוש", "קח", "לך", "(בראשית", "יד,", "כא)"]

abbrev cites (p : Person) (chapter : Nat) := (p = «shmuel-(amora)» ∧ chapter = 15) ∨ (p = «rabbi-yochanan-b-napacha» ∧ chapter = 14)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["במה", "אדע", "כי", "אירשנה"] ∧
     (words.drop 27).take 6 = ["תן", "לי", "הנפש", "והרכוש", "קח", "לך"]) ∧
    (cites «shmuel-(amora)» 15 ∧ cites «rabbi-yochanan-b-napacha» 14 ∧ 14 < 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["ושמואל", "אמר", "מפני", "שהפריז"] ∧
     (words.drop 16).take 4 = ["ורבי", "יוחנן", "אמר", "שהפריש"]) ∧
    (¬ (cites «shmuel-(amora)» n ∧ cites «rabbi-yochanan-b-napacha» n)) := by
  refine ⟨by decide, ?_⟩
  have h : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  have g := Ne.symm h
  simp [cites, h, g]
  omega

end Talmud.AbrahamExplanatoryVerses

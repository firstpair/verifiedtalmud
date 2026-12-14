import VerifiedTalmud.Catalog
/-! 7b:8–9. One built inside the courtyard shuts out the cries of the poor; the first flag marks a gatehouse inside, which blocks whatever the door. Outside the courtyard, a gatehouse blocks the poor only when it has a door; the flag marks the door. -/
namespace Talmud.GatehouseThatShutsOutThePoor
open Catalog

def paragraph8 : List String := ["גמ׳", "למימרא", "דבית", "שער", "מעליותא", "היא", "והא", "ההוא", "חסידא", "דהוה", "רגיל", "אליהו", "דהוה", "משתעי", "בהדיה", "עבד", "בית", "שער", "ותו", "לא", "משתעי", "בהדיה", "לא", "קשיא", "הא", "מגואי", "הא", "מבראי"]
def paragraph9 : List String := ["ואי", "בעית", "אימא", "הא", "והא", "מבראי", "ולא", "קשיא", "הא", "דאית", "ליה", "דלת", "הא", "דלית", "ליה", "דלת", "אי", "בעית", "אימא", "הא", "והא", "דאית", "ליה", "דלת", "ולא", "קשיא", "הא", "דאית", "ליה", "פותחת", "הא", "דלית", "ליה", "פותחת", "אי", "בעית", "אימא", "הא", "והא", "דאית", "ליה", "פותחת", "ולא", "קשיא", "הא", "דפותחת", "דידיה", "מגואי", "הא", "דפותחת", "דידיה", "מבראי:"]

def words : List String := paragraph8 ++ paragraph9
abbrev gatehouseBlocks (inside hasDoor : Bool) := inside || hasDoor

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 11).take 2 = ["אליהו", "דהוה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 24).take 4 = ["הא", "מגואי", "הא", "מבראי"]) ∧
    (gatehouseBlocks true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 36).take 8 = ["הא", "דאית", "ליה", "דלת", "הא", "דלית", "ליה", "דלת"]) ∧
    (gatehouseBlocks false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GatehouseThatShutsOutThePoor

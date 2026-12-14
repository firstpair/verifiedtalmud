import VerifiedTalmud.Catalog
/-! 107b:13–14. The first flag marks a green glaze, the second cracks in the glaze. White and black glazed vessels are permitted, as Rav Zevid ruled. Green glaze absorbs and is forbidden; white or black vessels with cracks are forbidden too. -/
namespace Talmud.GlazedVesselsByColor
open Catalog

def paragraph13 : List String := ["והלכתא", "כותיה", "דרב", "זביד", "בקוניא", "דאמר", "רב", "זביד", "הני", "מאני", "דקוניא", "חיורי", "ואוכמי", "שרו"]
def paragraph14 : List String := ["ירוקי", "אסירי", "ולא", "אמרן", "אלא", "דלית", "בהו", "קרטופני", "אבל", "אית", "בהו", "קרטופני", "אסירי:"]

def words : List String := paragraph13 ++ paragraph14
abbrev permitted (green cracked : Bool) := !green && !cracked

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 2 = ["דרב", "זביד"]) else
  false

theorem textualCase (g c : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 11).take 3 = ["חיורי", "ואוכמי", "שרו"]) ∧
    (permitted false false = true ∧ (permitted g c = true → g = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

theorem consequence (g c : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 22).take 4 = ["אבל", "אית", "בהו", "קרטופני"]) ∧
    (permitted true c = false ∧ permitted g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.GlazedVesselsByColor

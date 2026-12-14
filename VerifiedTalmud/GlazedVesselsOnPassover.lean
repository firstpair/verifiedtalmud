import VerifiedTalmud.Catalog
/-! 30b:7–8. Colors: 0 green, 1 black, 2 white. Green glaze and vessels with cracks were clearly forbidden; the question was black and white glaze. The second flag marks liquid seen seeping through the vessel. Ameimar saw it, so these vessels absorb and are forbidden too. -/
namespace Talmud.GlazedVesselsOnPassover
open Catalog

def paragraph7 : List String := ["בעו", "מיניה", "מאמימר", "הני", "מאני", "דקוניא", "מהו", "לאישתמושי", "בהו", "בפסחא", "ירוקא", "לא", "תיבעי", "לך", "דודאי", "אסירי", "כי", "תיבעי", "לך", "אוכמי", "וחיורי", "מאי", "והיכא", "דאית", "בהו", "קרטופני", "לא", "תיבעי", "לך", "דודאי", "אסירי", "כי", "תיבעי", "לך", "דשיעי", "מאי"]
def paragraph8 : List String := ["א\"ל", "חזינא", "להו", "דמידייתי", "אלמא", "בלעי", "ואסירי", "והתורה", "העידה", "על", "כלי", "חרס", "שאינו", "יוצא", "מידי", "דופיו", "לעולם"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbiddenBefore (color : Nat) (cracked : Bool) : Bool := color == 0 || cracked
abbrev forbiddenAfter (color : Nat) (exudes : Bool) : Bool := color == 0 || exudes

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 2).take 1 = ["מאמימר"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     (words.drop 10).take 6 = ["ירוקא", "לא", "תיבעי", "לך", "דודאי", "אסירי"]) ∧
    (forbiddenBefore 0 false = true ∧ forbiddenBefore 1 true = true ∧ forbiddenBefore 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «amemar» = true ∧
     (words.drop 40).take 3 = ["אלמא", "בלעי", "ואסירי"]) ∧
    (forbiddenAfter 1 true = true ∧ forbiddenAfter 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GlazedVesselsOnPassover

import VerifiedTalmud.Catalog
/-! 79b:17. Rav’s description continues over the page. Both guarding by the attendants and refraining from tasting its fruit are conditions of this sign. Holding the first fixed makes the second decisive. Compare Rav’s example with Shmuel’s declaration about dates for festival beer. The elders of Pumbedita are reported by Ameimar to follow Shmuel. Compare the two specified signs without assuming a complete law of evidence. -/
namespace Talmud.HowTheTreeIsClassified
open Catalog

def words : List String := ["אמר", "אמימר", "הא", "נמי", "סבי", "דפומבדיתא", "אמרינהו", "דאיתמר", "איזו", "היא", "אשירה", "סתם"]
def context79bp18 : List String := ["אמר", "רב", "כל", "שמשרתי", "עו\"ג", "שומרין", "אותה"]
def context80ap2 : List String := ["ושמואל", "אמר", "כגון", "דאמרי", "הני", "תמרי", "לשיכרא", "דבי", "נצרפי", "דשתו", "ליה", "ביום", "חגם", "(אמר", "אמימר)", "ואמרו", "לי", "סבי", "דפומבדיתא", "הלכתא", "כוותיה", "דשמואל"]
def context80ap1 : List String := ["ואין", "טועמין", "מפירותיה"]


def guardedTest (guarded tasted : Bool) := guarded && !tasted
def declaredTest (dedicated : Bool) := dedicated

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 2 = ["אמר", "אמימר"]) else
  if p = «rav» then decide ((context79bp18.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((context80ap2.drop 0).take 2 = ["ושמואל", "אמר"]) else
  false

theorem conduct (g : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav» = true ∧
     (context80ap1.drop 0).take 3 = ["ואין", "טועמין", "מפירותיה"] ∧
     (words.drop 2).take 5 = ["הא", "נמי", "סבי", "דפומבדיתא", "אמרינהו"] ∧
     (words.drop 8).take 4 = ["איזו", "היא", "אשירה", "סתם"]) ∧
    (guardedTest g false ≠ guardedTest g true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem declaration (d g t : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context80ap1.drop 0).take 3 = ["ואין", "טועמין", "מפירותיה"] ∧
     (context80ap2.drop 17).take 5 = ["סבי", "דפומבדיתא", "הלכתא", "כוותיה", "דשמואל"] ∧
     (words.drop 0).take 2 = ["אמר", "אמימר"] ∧
     (words.drop 8).take 4 = ["איזו", "היא", "אשירה", "סתם"]) ∧
    ((declaredTest d = true ∧ guardedTest g t = false) ↔ d = true ∧ (g = false ∨ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> cases t <;> decide

end Talmud.HowTheTreeIsClassified

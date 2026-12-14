import VerifiedTalmud.Catalog
/-! 40a:6. Moving fringes from garment to garment, lighting from lamp to lamp, and dragging. He followed Rav’s stringencies and not his leniencies; the second flag marks one of the three exceptions. -/
namespace Talmud.ThreeLikeShmuel
open Catalog

def words : List String := ["ואי", "לא", "שמיעא", "'", "ודאי", "עביד.", "דאמר", "אביי", "כל", "מילי", "דמר", "עביד", "כרב", "בר", "מהני", "תלת", "דעביד", "כשמואל", "מטילין", "מבגד", "לבגד", "ומדליקין", "מנר", "לנר", "והלכה", "כר\"ש", "בגרירה", "כחומרי", "דרב", "עביד", "כקולי", "דרב", "לא", "עביד"]

abbrev followsRav (stringency exception : Bool) : Bool := stringency && !exception

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 4 = ["דאמר", "אביי", "כל", "מילי"]) else
  if p = «rav» then decide ((words.drop 11).take 4 = ["עביד", "כרב", "בר", "מהני"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["דעביד", "כשמואל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 5 = ["בר", "מהני", "תלת", "דעביד", "כשמואל"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 7 = ["כחומרי", "דרב", "עביד", "כקולי", "דרב", "לא", "עביד"]) ∧
    (followsRav true false = true ∧ followsRav false false = false ∧ followsRav true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeLikeShmuel

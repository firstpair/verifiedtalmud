import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41a:18. In Rav Tovi bar Kisna’s report of Shmuel, a garment reserved for burial is exempt while stored. The next line nonetheless calls for fringes at burial. Model respect at burial as a second reason for attachment. It changes the result only for something outside the ordinary-wear rule. -/
namespace Talmud.BurialFringesTwoGrounds
open Catalog

def words : List String := ["בההיא", "שעתא", "ודאי", "רמינן", "ליה", "משום", "(משלי", "יז,", "ה)", "לועג", "לרש", "חרף", "עושהו"]

def context41ap17 : List String := ["אמר", "רב", "טובי", "בר", "קיסנא", "אמר", "שמואל", "כלי", "קופסא", "חייבין", "בציצית", "ומודה", "שמואל", "בזקן", "שעשאה", "לכבודו", "שפטורה", "מ\"ט", "(דברים", "כב,", "יב)", "אשר", "תכסה", "בה", "אמר", "רחמנא", "האי", "לאו", "לאיכסויי", "עבידא"]
def attach (forOrdinaryWear atBurial : Bool) := forOrdinaryWear || atBurial
def inPassage (p : Person) : Bool :=
  if p = «rav-tovi-b-kisna» then decide ((context41ap17.drop 1).take 4 = ["רב", "טובי", "בר", "קיסנא"]) else
  if p = «shmuel-(amora)» then decide ((context41ap17.drop 5).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-tovi-b-kisna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["בההיא", "שעתא", "ודאי", "רמינן", "ליה"]) ∧
    (((context41ap17.drop 11).take 6 = ["ומודה", "שמואל", "בזקן", "שעשאה", "לכבודו", "שפטורה"]) ∧ (attach false false = false ∧ attach false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (wear : Bool) :
    (inPassage «rav-tovi-b-kisna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["לועג", "לרש", "חרף", "עושהו"]) ∧
    (((context41ap17.drop 11).take 6 = ["ומודה", "שמואל", "בזקן", "שעשאה", "לכבודו", "שפטורה"]) ∧ (attach wear true ≠ attach wear false ↔ wear = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases wear <;> decide

end Talmud.BurialFringesTwoGrounds

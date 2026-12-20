import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:11. Compare the two lists reported in the West. Zeira appears in both. Keep Yosei bar Ḥama and Rava son of Rav Yosef bar Ḥama distinct. Allow the two positions on covering the blood to exchange places independently of the choice of the other participant. The answer is stable across transmissions only if assigned to Zeira. -/
namespace Talmud.WhoDisputesTheCaseOfTheKoy
open Catalog

def words : List String := ["אמרי", "במערבא", "פליגי", "בה", "ר'", "יוסי", "בר", "חמא", "ור'", "זירא", "ואמרי", "לה", "רבא", "בריה", "דרב", "יוסף", "בר", "חמא", "ור'", "זירא", "חד", "אמר", "כוי", "הרי", "הוא", "כצואה", "וחד", "אמר", "כוי", "אינו", "כצואה"]


def counterpart (later : Bool) : Person := if later then «rava» else «rabbi-yosei-b-hama»
def likens (later zeira : Bool) : Person := if zeira then «rav-zera» else counterpart later

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yosei-b-hama» then decide ((words.drop 5).take 3 = ["יוסי", "בר", "חמא"]) else
  if p = «rav-zera» then decide ((words.drop 9).take 1 = ["זירא"]) else
  if p = «rava» then decide ((words.drop 12).take 6 = ["רבא", "בריה", "דרב", "יוסף", "בר", "חמא"]) else
  false

theorem stableParticipant (v : Bool) :
    (inPassage «rabbi-yosei-b-hama» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 15 = ["יוסי", "בר", "חמא", "ור'", "זירא", "ואמרי", "לה", "רבא", "בריה", "דרב", "יוסף", "בר", "חמא", "ור'", "זירא"]) ∧
    (counterpart v ≠ «rav-zera» ∧ counterpart v ≠ counterpart (!v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem unassignedComparison (z v : Bool) :
    (inPassage «rabbi-yosei-b-hama» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 11 = ["חד", "אמר", "כוי", "הרי", "הוא", "כצואה", "וחד", "אמר", "כוי", "אינו", "כצואה"]) ∧
    ((likens false z = likens true z ↔ z = true) ∧ likens v z ≠ likens v (!z)) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases v <;> decide

end Talmud.WhoDisputesTheCaseOfTheKoy

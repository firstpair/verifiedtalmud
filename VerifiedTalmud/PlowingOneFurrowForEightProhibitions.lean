import VerifiedTalmud.Catalog
/-! 21b:1–2. Plowing with an ox and a donkey together counts once; both animals being consecrated counts twice; the remaining five are diverse kinds in a vineyard, the Sabbatical Year, a Festival, a priest and a nazirite in a place of impurity. He adds wearing a garment of diverse kinds; the Sages answer that it is not of the same kind. -/
namespace Talmud.PlowingOneFurrowForEightProhibitions
open Catalog

def paragraph1 : List String := ["יש", "חורש", "תלם", "א'", "וחייב", "עליו", "משום", "שמונה", "לאוין", "החורש", "בשור", "וחמור", "והן", "מוקדשין", "וכלאים", "בכרם", "ובשביעית", "ויום", "טוב", "וכהן", "ונזיר", "בבית", "הטומאה"]
def paragraph2 : List String := ["חנניא", "בן", "חכינאי", "אומר", "אף", "הלובש", "כלאים", "אמרו", "לו", "אינו", "השם", "אמר", "להם", "אף", "הנזיר", "לא", "הוא", "השם:"]

def words : List String := paragraph1 ++ paragraph2
abbrev listed (plowing consecrated others : Nat) : Nat := plowing + consecrated + others
abbrev lashes (base : Nat) (wearsKilayim : Bool) : Nat := base + (if wearsKilayim then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-hakhinai» then decide ((words.drop 23).take 4 = ["חנניא", "בן", "חכינאי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hananyah-b-hakhinai» = true ∧
     (words.drop 4).take 5 = ["וחייב", "עליו", "משום", "שמונה", "לאוין"]) ∧
    (listed 1 2 5 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hananyah-b-hakhinai» = true ∧
     (words.drop 27).take 3 = ["אף", "הלובש", "כלאים"]) ∧
    (lashes 8 true = 9 ∧ lashes 8 false = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlowingOneFurrowForEightProhibitions

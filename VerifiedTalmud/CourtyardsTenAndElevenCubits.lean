import VerifiedTalmud.Catalog
/-! 9b:12–13. gap is the difference in handbreadths between a large courtyard of eleven cubits and a small one of ten, at six handbreadths to the cubit. g is the distance from a wall. Ravina places the small courtyard two handbreadths from one wall and four from the other; lavud bridges less than three, so the four-handbreadth side is not bridged. Ravina is taken as Ravina I. -/
namespace Talmud.CourtyardsTenAndElevenCubits
open Catalog

def paragraph12 : List String := ["וכי", "תימא", "דמפלגי", "טובא", "והא", "תני", "רב", "אדא", "בר", "אבימי", "קמיה", "דר'", "חנינא", "קטנה", "בעשר", "גדולה", "באחת", "עשרה"]
def paragraph13 : List String := ["אמר", "רבינא", "במופלגין", "מכותל", "זה", "בשנים", "ומכותל", "זה", "בד'"]

def words : List String := paragraph12 ++ paragraph13
abbrev handbreadthsPerCubit : Nat := 6
abbrev lavud (gap : Nat) : Prop := gap < 3

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-avimi» then decide ((words.drop 5).take 5 = ["תני", "רב", "אדא", "בר", "אבימי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 3 = ["קמיה", "דר'", "חנינא"]) else
  if p = «ravina-(i)» then decide ((words.drop 18).take 3 = ["אמר", "רבינא", "במופלגין"]) else
  false

theorem textualCase (gap : Nat) :
    (inPassage «rav-adda-b-avimi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 13).take 5 = ["קטנה", "בעשר", "גדולה", "באחת", "עשרה"]) ∧
    (gap = (11 - 10) * handbreadthsPerCubit → gap = 6) := by
  refine ⟨by decide, ?_⟩
  unfold handbreadthsPerCubit
  omega

theorem consequence (g : Nat) :
    (inPassage «rav-adda-b-avimi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 20).take 7 = ["במופלגין", "מכותל", "זה", "בשנים", "ומכותל", "זה", "בד'"]) ∧
    (2 + 4 = (11 - 10) * handbreadthsPerCubit ∧ (g ≥ 4 → ¬ lavud g)) := by
  refine ⟨by decide, ?_⟩
  unfold lavud handbreadthsPerCubit
  omega

end Talmud.CourtyardsTenAndElevenCubits

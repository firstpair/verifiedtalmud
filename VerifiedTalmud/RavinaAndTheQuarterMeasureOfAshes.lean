import VerifiedTalmud.Catalog
/-! 28a:3. Ravina asks Rav Ashi about Rabbi Eliezer’s threshold. In integral subunits, the least qualifying amount is the full measure divided by four and rounded up. A total of at least half a measure guarantees that one of any two portions reaches the quarter threshold. This only compares sizes and does not decide when the law combines portions. -/
namespace Talmud.RavinaAndTheQuarterMeasureOfAshes
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ר'", "יוחנן", "דאמר", "כמאן", "כר'", "אליעזר", "דתנן", "אפר", "שרופין", "ר\"א", "אומר", "שיעור'", "ברובע"]

def sufficient (amount unit : Nat) := unit ≤ 4*amount

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a u : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["א\"ל", "רבינא", "לרב", "אשי"] ∧
     (words.drop 11).take 2 = ["אפר", "שרופין"] ∧
     (words.drop 15).take 2 = ["שיעור'", "ברובע"]) ∧
    (sufficient a u ↔ (u+3)/4 ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

theorem consequence (a b u : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 4 = ["אפר", "שרופין", "ר\"א", "אומר"] ∧
     (words.drop 16).take 1 = ["ברובע"]) ∧
    (u ≤ 2*(a+b) → sufficient a u ∨ sufficient b u) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

end Talmud.RavinaAndTheQuarterMeasureOfAshes

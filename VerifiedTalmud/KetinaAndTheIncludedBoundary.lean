import VerifiedTalmud.Catalog
/-! 58a:11. Scan all six-word windows. The answer quoted in Rav Ketina’s teaching recurs verbatim in the report from Rabbi Yannai’s school. In a discrete ordered model with the boundary at b, the inclusive and exclusive readings disagree only at the boundary itself. Two observations can both change classification only if they coincide. -/
namespace Talmud.KetinaAndTheIncludedBoundary
open Catalog

def words : List String := ["איבעיא", "להו", "מקום", "חבק", "כלפנים", "או", "כלחוץ", "ת\"ש", "דתני", "רב", "קטינא", "עד", "מקום", "חבק", "וחבק", "עצמו", "כלפנים", "רב", "חייא", "בריה", "דרב", "אויא", "מתני", "לה", "בהדיא", "אמרי", "דבי", "רבי", "ינאי", "עד", "מקום", "חבק", "וחבק", "עצמו", "כלפנים"]

def windows := (List.range words.length).filter fun i => (words.drop i).take 6 == (words.drop 11).take 6

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 9).take 2 = ["רב", "קטינא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 27).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ketina» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 6 = ["עד", "מקום", "חבק", "וחבק", "עצמו", "כלפנים"] ∧
     (words.drop 25).take 4 = ["אמרי", "דבי", "רבי", "ינאי"]) ∧
    (windows = [11,29] ∧ ((words.drop 11).take 6).length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y b : Nat) :
    (inPassage «rav-ketina» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 2).take 5 = ["מקום", "חבק", "כלפנים", "או", "כלחוץ"] ∧
     (words.drop 14).take 3 = ["וחבק", "עצמו", "כלפנים"]) ∧
    (((x ≤ b ∧ ¬ x < b) ∧ (y ≤ b ∧ ¬ y < b)) ↔ x = y ∧ y = b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KetinaAndTheIncludedBoundary

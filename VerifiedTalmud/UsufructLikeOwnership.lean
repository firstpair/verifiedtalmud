import VerifiedTalmud.Catalog
/-! 136b:5–7. The first flag records that ownership of the produce counts as ownership of the land, as Rabbi Yoḥanan holds; the second that the land itself is owned. He keeps his general rule that produce rights are not ownership of the land; the father’s case is stated only to rule out another reasoning. -/
namespace Talmud.UsufructLikeOwnership
open Catalog

def paragraph5 : List String := ["רבי", "יוחנן", "אמר", "מביא", "וקורא", "קסבר", "קנין", "פירות", "כקנין", "הגוף", "דמי", "וריש", "לקיש", "אמר", "מביא", "ואינו", "קורא", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי"]
def paragraph6 : List String := ["אמר", "לך", "ר'", "יוחנן", "אף", "על", "גב", "דבעלמא", "קנין", "פירות", "כקנין", "הגוף", "דמי", "הכא", "אצטריך", "סלקא", "דעתך", "אמינא", "אבא", "לגבי", "בריה", "אחולי", "אחיל", "קא", "משמע", "לן"]
def paragraph7 : List String := ["ורבי", "שמעון", "בן", "לקיש", "אמר", "אף", "על", "גב", "דבעלמא", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי", "הכא", "אצטריך", "סלקא", "דעתך", "אמינא", "כל", "לגבי", "נפשיה", "אפילו", "במקום", "בריה", "נפשיה", "עדיפא", "ליה", "קא", "משמע", "לן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev recites (produceAsBody ownsBody : Bool) := ownsBody || produceAsBody

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 3 = ["וריש", "לקיש", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 3 = ["מביא", "וקורא", "קסבר"]) ∧
    (recites true false = true ∧ recites false false = false ∧ recites false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 54).take 10 = ["אף", "על", "גב", "דבעלמא", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי"]) ∧
    (recites p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UsufructLikeOwnership

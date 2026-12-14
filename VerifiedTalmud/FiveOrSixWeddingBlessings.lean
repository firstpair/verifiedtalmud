import VerifiedTalmud.Catalog
/-! 8a:7–8. Levi recited five blessings and Rav Asi six. Rav Asi is not linked here. The Gemara proposes that the dispute turns on one creation or two. Four other blessings are assumed fixed. -/
namespace Talmud.FiveOrSixWeddingBlessings
open Catalog

def paragraph7 : List String := ["לוי", "איקלע", "לבי", "רבי", "בהלוליה", "דר\"ש", "בריה", "בריך", "חמש", "רב", "אסי", "איקלע", "לבי", "רב", "אשי", "בהלוליה", "דמר", "בריה", "בריך", "שית"]
def paragraph8 : List String := ["לימא", "בהא", "קמיפלגי", "דמ\"ס", "חדא", "יצירה", "הואי", "ומ\"ס", "שתי", "יצירות", "הואי"]

def words : List String := paragraph7 ++ paragraph8
abbrev blessings (creations : Nat) : Nat := 4 + creations

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 2 = ["לוי", "איקלע"]) else
  if p = «rabi» then decide ((words.drop 2).take 2 = ["לבי", "רבי"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 3 = ["לבי", "רב", "אשי"]) else
  false

theorem textualCase (levi asi : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 2 = ["בריך", "חמש"] ∧
     (words.drop 18).take 2 = ["בריך", "שית"]) ∧
    (levi = 5 → asi = 6 → asi = levi + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 3 = ["חדא", "יצירה", "הואי"] ∧
     (words.drop 28).take 3 = ["שתי", "יצירות", "הואי"]) ∧
    (blessings 1 = 5 ∧ blessings 2 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveOrSixWeddingBlessings

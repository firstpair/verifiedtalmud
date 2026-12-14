import VerifiedTalmud.Catalog
/-! 14a:12. They sang three titles: great one of his people (1), leader of his nation (2), illuminating candle (3). They blessed his coming in peace after the three titles. -/
namespace Talmud.SongForRabbiAbbahu
open Catalog

def words : List String := ["ר'", "אבהו", "כי", "הוה", "אתי", "ממתיבתא", "לבי", "קיסר", "נפקי", "מטרוניתא", "דבי", "קיסר", "ומשריין", "ליה", "רבה", "דעמיה", "מדברנא", "דאומתיה", "בוצינא", "דנהורא", "בריך", "מתייך", "לשלם:"]

abbrev titles : List Nat := [1, 2, 3]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["ר'", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 14).take 6 = ["רבה", "דעמיה", "מדברנא", "דאומתיה", "בוצינא", "דנהורא"]) ∧
    (titles.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 20).take 2 = ["בריך", "מתייך"]) ∧
    (titles = [1, 2, 3] ∧ 3 ∈ titles) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SongForRabbiAbbahu

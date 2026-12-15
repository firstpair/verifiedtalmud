import VerifiedTalmud.Catalog
/-! 53b:13. The edition explains the two speakers in darkness as roosters. The first wording asks directly for them. The extra word referring to the coals specifies the preparation. The same three-word image occurs twice. -/
namespace Talmud.AbbahusSpeakersInTheDark
open Catalog

def words : List String := ["רבי", "אבהו", "כי", "הוה", "משתעי", "בלשון", "חכמה", "הוה", "אמר", "הכי", "אתריגו", "לפחמין", "ארקיעו", "לזהבין", "ועשו", "לי", "שני", "מגידי", "בעלטה", "איכא", "דאמרי", "ויעשו", "לי", "בהן", "שני", "מגידי", "בעלטה"]

abbrev ending := (words.reverse.take 3).reverse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 14).take 5 = ["ועשו", "לי", "שני", "מגידי", "בעלטה"]) ∧
    (words.contains "ועשו" = true ∧ ending = ["שני","מגידי","בעלטה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 21).take 6 = ["ויעשו", "לי", "בהן", "שני", "מגידי", "בעלטה"]) ∧
    (words.contains "בהן" = true ∧ (words.filter (fun w => w == "מגידי")).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbahusSpeakersInTheDark

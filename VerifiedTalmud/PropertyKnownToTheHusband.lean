import VerifiedTalmud.Catalog
/-! 78a:4–6. The first input marks property known to the husband, the second property that came to her before betrothal. ר"ש in the Mishnah is read as Rabbi Shimon bar Yoḥai. He voids, after the fact, a sale of property the husband knew of, and upholds a sale of property he did not know of. The inputs are as before. The school of Rabbi Yannai explain that such property came to her while the right was hers, so a sale stands whatever the husband knew. -/
namespace Talmud.PropertyKnownToTheHusband
open Catalog

def paragraph4 : List String := ["ר\"ש", "חולק", "בין", "נכסים", "לנכסים", "נכסים", "הידועין", "לבעל", "לא", "תמכור", "ואם", "מכרה", "ונתנה", "בטל", "שאינן", "ידועין", "לבעל", "לא", "תמכור", "ואם", "מכרה", "ונתנה", "קיים:"]
def paragraph5 : List String := ["גמ׳", "מאי", "שנא", "רישא", "דלא", "פליגי", "ומאי", "שנא", "סיפא", "דפליגי"]
def paragraph6 : List String := ["אמרי", "דבי", "רבי", "ינאי", "רישא", "בזכותה", "נפלו", "סיפא", "בזכותו", "נפלו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev saleStands (knownToHusband fellBeforeBetrothal : Bool) : Bool := fellBeforeBetrothal || !knownToHusband

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ר\"ש", "חולק"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 9 = ["נכסים", "הידועין", "לבעל", "לא", "תמכור", "ואם", "מכרה", "ונתנה", "בטל"]) ∧
    (saleStands true false = false ∧ saleStands false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 3 = ["רישא", "בזכותה", "נפלו"]) ∧
    (saleStands k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PropertyKnownToTheHusband

import VerifiedTalmud.Catalog
/-! 15a:1–2. The first flag marks intercourse at the time a convoy of men of unflawed lineage passes, the second that a man left the town itself and had intercourse with her. Rabbi Ami requires that such a convoy was passing; without it she is not fit. The flags are as before. Raped at the time of the convoys she is fit for the priesthood; but if one man separated from Tzippori and had intercourse with her, the child is of unknown paternity and the convoy no longer helps. -/
namespace Talmud.RapedAtTheTimeOfTheConvoys
open Catalog

def paragraph1 : List String := ["בקרונות", "של", "ציפורי", "היה", "מעשה", "וכדרבי", "אמי", "דאמר", "רבי", "אמי", "והוא", "שהיתה", "סיעה", "של", "בני", "אדם", "כשרין", "עוברת", "לשם", "וכדר'", "ינאי", "דאמר", "ר'", "ינאי", "נבעלת", "בקרונות", "כשרה", "לכהונה"]
def paragraph2 : List String := ["בקרונות", "סלקא", "דעתך", "אלא", "נבעלת", "בשעת", "קרונות", "כשרה", "לכהונה", "אבל", "פירש", "אחד", "מציפורי", "ובעל", "הולד", "שתוקי"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitForPriesthood (convoyTime oneLeftTown : Bool) : Bool := convoyTime && !oneLeftTown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 8).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 20).take 1 = ["ינאי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 10).take 9 = ["והוא", "שהיתה", "סיעה", "של", "בני", "אדם", "כשרין", "עוברת", "לשם"]) ∧
    (fitForPriesthood false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 37).take 7 = ["אבל", "פירש", "אחד", "מציפורי", "ובעל", "הולד", "שתוקי"]) ∧
    (fitForPriesthood c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RapedAtTheTimeOfTheConvoys

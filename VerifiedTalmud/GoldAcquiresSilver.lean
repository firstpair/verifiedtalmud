import VerifiedTalmud.Catalog
/-! 44a:14–15. The first flag says the teaching is from Rabbi’s old age; the second that the party took the gold. Pulling the coin treated as goods acquires the other; in old age gold is the goods, so taking the gold acquires the silver. Gold, being valuable, was the currency and silver the goods, so taking the silver acquired the gold. -/
namespace Talmud.GoldAcquiresSilver
open Catalog

def paragraph14 : List String := ["גמ׳", "מתני", "ליה", "רבי", "לרבי", "שמעון", "בריה", "הזהב", "קונה", "את", "הכסף", "א\"ל", "רבי", "שנית", "לנו", "בילדותיך", "הכסף", "קונה", "את", "הזהב", "ותחזור", "ותשנה", "לנו", "בזקנותיך", "הזהב", "קונה", "את", "הכסף"]
def paragraph15 : List String := ["בילדותיה", "מאי", "סבר", "ובזקנותיה", "מאי", "סבר", "בילדותיה", "סבר", "דהבא", "דחשיב", "הוי", "טבעא", "כספא", "דלא", "חשיב", "הוי", "פירא", "וקני", "ליה", "פירא", "לטבעא", "בזקנותיה", "סבר", "כספא"]

def words : List String := paragraph14 ++ paragraph15
abbrev pullingAcquires (oldAge pulledGold : Bool) : Bool := pulledGold == oldAge

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 4 = ["מתני", "ליה", "רבי", "לרבי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 4).take 3 = ["לרבי", "שמעון", "בריה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 1).take 10 = ["מתני", "ליה", "רבי", "לרבי", "שמעון", "בריה", "הזהב", "קונה", "את", "הכסף"]) ∧
    (pullingAcquires true true = true ∧ pullingAcquires true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 34).take 6 = ["בילדותיה", "סבר", "דהבא", "דחשיב", "הוי", "טבעא"]) ∧
    (pullingAcquires false false = true ∧ pullingAcquires false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoldAcquiresSilver

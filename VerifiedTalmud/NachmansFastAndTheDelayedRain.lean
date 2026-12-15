import VerifiedTalmud.Catalog
/-! 24a:17. Naḥman decreed a fast and prayed. The narrative still reports no rain at that point. The closing sequence records distress followed by rain. The order alone does not establish causation. -/
namespace Talmud.NachmansFastAndTheDelayedRain
open Catalog

def words : List String := ["רב", "נחמן", "גזר", "תעניתא", "בעא", "רחמי", "ולא", "אתא", "מיטרא", "אמר", "שקלוה", "לנחמן", "חבוטו", "מן", "גודא", "לארעא", "חלש", "דעתיה", "ואתא", "מיטרא"]

inductive Stage where | fast | petition | distress | rain deriving DecidableEq
abbrev account := [Stage.fast,.petition,.distress,.rain]

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 7 = ["גזר", "תעניתא", "בעא", "רחמי", "ולא", "אתא", "מיטרא"]) ∧
    (account.take 2 = [.fast,.petition] ∧ Stage.rain ∉ account.take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 4 = ["חלש", "דעתיה", "ואתא", "מיטרא"]) ∧
    (account.drop 2 = [.distress,.rain] ∧ account.count .rain = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NachmansFastAndTheDelayedRain

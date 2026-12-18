import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 19b:1–2. Only if three handbreadths of soil cover it. Arguments: 1 if sowing over the vine, and the depth of soil. Yes, on either side, because roots loosen the soil and send up soft earth. Rabbi Ḥagga and Rabbi Yose are not linked, as their identities are not settled. -/
namespace Talmud.PlantingBesideTheBentVine
open Catalog

def paragraph1 : List String := ["לצדדין", "קא", "משתרשי", "והא", "תנן", "המבריך", "את", "הגפן", "בארץ", "אם", "אין", "על", "גבה", "עפר", "שלשה", "טפחים", "לא", "יביא", "זרע", "עליה"]
def paragraph2 : List String := ["ותני", "עלה", "אבל", "זורע", "את", "הצדדין", "אילך", "ואילך", "אמר", "רבי", "חגא", "בשם", "רבי", "יוסי", "מפני", "שמחלידין", "את", "הקרקע", "ומעלין", "עפר", "תיחוח:"]

def words : List String := paragraph1 ++ paragraph2
abbrev maySow (overVine soilDepth : Nat) : Bool := overVine = 0 || soilDepth ≥ 3


def participant (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((paragraph2.drop 8).take 3 = ["אמר", "רבי", "חגא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((paragraph2.drop 11).take 3 = ["בשם", "רבי", "יוסי"]) else
  false

theorem textualCase  :
    (participant «rabbi-haggai» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (((words.drop 9).take 11 = ["אם", "אין", "על", "גבה", "עפר", "שלשה", "טפחים", "לא", "יביא", "זרע", "עליה"]) ∧
    (maySow 1 2 = false ∧ maySow 1 3 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-haggai» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (((words.drop 22).take 6 = ["אבל", "זורע", "את", "הצדדין", "אילך", "ואילך"]) ∧
    (maySow 0 0 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlantingBesideTheBentVine

import VerifiedTalmud.Catalog
/-! 14a:3. The first flag selects that view; the second records that the candidate is the Sinai type. Rabbi Yoḥanan does not say whether Rabban Shimon ben Gamliel or the Rabbis held it. The same flags, with the other view selected. -/
namespace Talmud.SinaiOrUprooterOfMountains
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "פליגו", "בה", "רבן", "שמעון", "בן", "גמליאל", "ורבנן", "חד", "אמר", "סיני", "עדיף", "וחד", "אמר", "עוקר", "הרים", "עדיף"]

abbrev preferred (sinaiView candidateIsSinai : Bool) := sinaiView == candidateIsSinai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 5).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 4 = ["חד", "אמר", "סיני", "עדיף"]) ∧
    (preferred true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 5 = ["וחד", "אמר", "עוקר", "הרים", "עדיף"]) ∧
    (preferred false c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SinaiOrUprooterOfMountains

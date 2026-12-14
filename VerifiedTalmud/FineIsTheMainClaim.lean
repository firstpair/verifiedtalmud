import VerifiedTalmud.Catalog
/-! 38b:3. Record the attribution as stated. The reason given is that the claimant chiefly demands the fine. Rabbi Shimon of the Mishnah is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.FineIsTheMainClaim
open Catalog

def words : List String := ["אנסת", "ופתית", "את", "בתי", "כו':", "אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "מאי", "טעמא", "דרבי", "שמעון", "הואיל", "ועיקר", "קנס", "הוא", "תובע"]

abbrev reportedBy (p : Person) : Option Person := if p = «rabbi-chiyya-b-abba» then some «rabbi-yochanan-b-napacha» else none
abbrev explains (p : Person) : Option Person := if p = «rabbi-yochanan-b-napacha» then some «shimon-bar-yochai» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 7).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 8 = ["אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן"]) ∧
    (reportedBy «rabbi-chiyya-b-abba» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 9 = ["מאי", "טעמא", "דרבי", "שמעון", "הואיל", "ועיקר", "קנס", "הוא", "תובע"]) ∧
    (explains «rabbi-yochanan-b-napacha» = some «shimon-bar-yochai» ∧ reportedBy «rabbi-yochanan-b-napacha» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FineIsTheMainClaim

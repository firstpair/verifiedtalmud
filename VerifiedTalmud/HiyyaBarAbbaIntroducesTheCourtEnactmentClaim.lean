import VerifiedTalmud.Catalog
/-! 17a:24. Read the two reporting formulas in order, with Yohanan as the source. The final four words give the case. The disposition lies beyond this paragraph. -/
namespace Talmud.HiyyaBarAbbaIntroducesTheCourtEnactmentClaim
open Catalog

def words : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הטוען", "אחר", "מעשה", "ב\"ד"]

abbrev transmission := [«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»]
abbrev claim := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן"]) ∧
    (transmission.head? = some «rabbi-chiyya-b-abba» ∧ transmission.getLast? = some «rabbi-yochanan-b-napacha» ∧ transmission.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["הטוען", "אחר", "מעשה", "ב\"ד"]) ∧
    (claim = ["הטוען","אחר","מעשה","ב\"ד"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiyyaBarAbbaIntroducesTheCourtEnactmentClaim

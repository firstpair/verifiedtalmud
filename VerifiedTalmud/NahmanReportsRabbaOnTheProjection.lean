import VerifiedTalmud.Catalog
/-! 77b:10. The fragment introduces the teaching about a projection on 78a. Read the two speech verbs from reporter to source. The original authority precedes the later reporter in transmission. -/
namespace Talmud.NahmanReportsRabbaOnTheProjection
open Catalog

def words : List String := ["ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"]

abbrev spokenOrder := [«rav-nachman-b-yaakov»,«rabbah-b-avuha»]
abbrev transmission := spokenOrder.reverse

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 7 = ["ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"]) ∧
    (spokenOrder.head? = some «rav-nachman-b-yaakov» ∧ spokenOrder.getLast? = some «rabbah-b-avuha» ∧ spokenOrder.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 3).take 4 = ["אמר", "רבה", "בר", "אבוה"]) ∧
    (transmission = [«rabbah-b-avuha»,«rav-nachman-b-yaakov»] ∧ transmission ≠ spokenOrder) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahmanReportsRabbaOnTheProjection

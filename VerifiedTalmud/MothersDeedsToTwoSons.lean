import VerifiedTalmud.Catalog
/-! 151a:7. He treated the evening deed as binding, a gift that the later deed could not retract. Rav Ukva bar Ḥama is identified with Mar Ukva bar Ḥama, Rami’s brother. He treated it as a deathbed gift, which the morning deed retracted. -/
namespace Talmud.MothersDeedsToTwoSons
open Catalog

def words : List String := ["אימיה", "דרמי", "בר", "חמא", "באורתא", "כתבתינהו", "לנכסה", "לרמי", "בר", "חמא", "בצפרא", "כתבתינהו", "לרב", "עוקבא", "בר", "חמא", "אתא", "רמי", "בר", "חמא", "לקמיה", "דרב", "ששת", "אוקמיה", "בנכסי", "אזל", "רב", "עוקבא", "בר", "חמא", "קמיה", "דרב", "נחמן", "אוקמיה", "בנכסי"]

abbrev firstDeedHolds (deathbedGift laterRetracted : Bool) := !(deathbedGift && laterRetracted)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 17).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «mar-ukva-b-chama» then decide ((words.drop 13).take 3 = ["עוקבא", "בר", "חמא"]) else
  if p = «rav-sheshet» then decide ((words.drop 22).take 1 = ["ששת"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «mar-ukva-b-chama» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 9 = ["אתא", "רמי", "בר", "חמא", "לקמיה", "דרב", "ששת", "אוקמיה", "בנכסי"]) ∧
    (firstDeedHolds false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «mar-ukva-b-chama» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 25).take 10 = ["אזל", "רב", "עוקבא", "בר", "חמא", "קמיה", "דרב", "נחמן", "אוקמיה", "בנכסי"]) ∧
    (firstDeedHolds true true = false ∧ firstDeedHolds true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MothersDeedsToTwoSons

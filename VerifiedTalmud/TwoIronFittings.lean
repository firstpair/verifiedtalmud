import VerifiedTalmud.Catalog
/-! 51b:10. Two animals and their equipment in the explanations of the Mishnah. -/
namespace Talmud.TwoIronFittings
open Catalog

def words : List String := ["גמ׳", "מאי", "נאקה", "בחטם", "אמר", "רבה", "בר", "בר", "חנה", "נאקתא", "חיורתי", "בזממא", "דפרזלא:", "ולובדקים", "בפרומביא:", "אמר", "רב", "הונא", "חמרא", "לובא", "בפגי", "דפרזלא"]

def animal (p : Person) := if p = «rabbah-bar-bar-chanah» then (words.drop 9).take 2 else if p = «rav-huna» then (words.drop 18).take 2 else []
def gear (p : Person) := if p = «rabbah-bar-bar-chanah» then (words.drop 11).take 2 else if p = «rav-huna» then words.drop 20 else []
theorem animals : animal «rabbah-bar-bar-chanah» = ["נאקתא","חיורתי"] ∧ animal «rav-huna» = ["חמרא","לובא"] := by decide
theorem terms : (gear «rabbah-bar-bar-chanah»).head? ≠ (gear «rav-huna»).head? ∧ gear «rabbah-bar-bar-chanah» = ["בזממא","דפרזלא:"] ∧
    gear «rav-huna» = ["בפגי","דפרזלא"] := by decide

end Talmud.TwoIronFittings

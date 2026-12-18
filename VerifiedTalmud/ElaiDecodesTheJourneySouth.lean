import VerifiedTalmud.Catalog
/-! 53b:17. The answer is attributed to Elai, indexed under the amoraic Ilai entry for this folio. Abbahu is the person whose whereabouts are sought. It reads the one who crowns as the Nasi and Mephibosheth as a designation for the southern sages. The biblical figure is an allusion. -/
namespace Talmud.ElaiDecodesTheJourneySouth
open Catalog

def words : List String := ["אמרי", "ליה", "לרבי", "אלעאי", "הצפיננו", "הכין", "רבי", "אבהו", "[צפון]", "אמר", "להן", "נתייעץ", "במכתיר", "והנגיב", "למפיבשת"]

inductive Stop1243 where
  | nasi | southernSages
  deriving DecidableEq
open Stop1243
abbrev itinerary1243 := [nasi,southernSages]
abbrev exchange1243 := («rabbi-ilai-(ii)»,«rabbi-abahu»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(ii)» then decide ((words.drop 2).take 2 = ["לרבי", "אלעאי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilai-(ii)» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 9 = ["אמרי", "ליה", "לרבי", "אלעאי", "הצפיננו", "הכין", "רבי", "אבהו", "[צפון]"]) ∧
    (exchange1243.1 = «rabbi-ilai-(ii)» ∧ exchange1243.2 = «rabbi-abahu» ∧ «rabbi-ilai-(ii)» ≠ «rabbi-abahu») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ilai-(ii)» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 4 = ["נתייעץ", "במכתיר", "והנגיב", "למפיבשת"]) ∧
    (itinerary1243.head? = some nasi ∧ itinerary1243.getLast? = some southernSages ∧ itinerary1243 ≠ itinerary1243.reverse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElaiDecodesTheJourneySouth

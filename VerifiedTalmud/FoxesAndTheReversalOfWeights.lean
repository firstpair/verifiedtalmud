import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14a:14. Preserve the parenthesized given name and the repetition of foxes around the word sons. In a two-level model one person treats even severe duties as light, the other even light duties as severe. Assume ordinary assessments otherwise. -/
namespace Talmud.FoxesAndTheReversalOfWeights
open Catalog

def words : List String := ["ותעלולים", "ימשלו", "בם", "אמר", "רב", "(פפא)", "בר", "יעקב", "תעלי", "בני", "תעלי", "ולא", "נתקררה", "דעתו", "עד", "שאמר", "להם", "ירהבו", "הנער", "בזקן", "(והנקלה", "בנכבד)", "אלו", "בני", "אדם", "שמנוערין", "מן", "המצות", "ירהבו", "במי", "שממולא", "במצות", "כרמון", "והנקלה", "בנכבד", "יבא", "מי", "שחמורות", "דומות", "עליו", "כקלות", "וירהבו", "במי", "שקלות", "דומות", "עליו", "כחמורות"]

abbrev gloss := (words.drop 8).take 3
abbrev asSevere (lenient severe : Bool) := (severe && !lenient) || (!severe && !lenient)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa-b-yaakov» then decide ((words.drop 4).take 4 = ["רב", "(פפא)", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa-b-yaakov» = true ∧
     (words.drop 3).take 8 = ["אמר", "רב", "(פפא)", "בר", "יעקב", "תעלי", "בני", "תעלי"]) ∧
    (gloss = ["תעלי","בני","תעלי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa-b-yaakov» = true ∧
     (words.drop 35).take 6 = ["יבא", "מי", "שחמורות", "דומות", "עליו", "כקלות"] ∧
     (words.drop 41).take 6 = ["וירהבו", "במי", "שקלות", "דומות", "עליו", "כחמורות"]) ∧
    (asSevere true s = false ∧ asSevere false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FoxesAndTheReversalOfWeights

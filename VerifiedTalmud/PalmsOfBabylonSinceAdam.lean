import VerifiedTalmud.Catalog
/-! 46b:16. The flags mark that they set out from Pum Nahara and that they reached the palm grove of Babylonia. The escort covered both ends. Rav Kahana, the escort, is left unnamed under the project rule. The flags mark that the palms are in Babylonia and that they stand from the days of Adam. The question asks whether both hold. -/
namespace Talmud.PalmsOfBabylonSinceAdam
open Catalog

def words : List String := ["רב", "כהנא", "אלויה", "לרב", "שימי", "בר", "אשי", "מפום", "נהרא", "עד", "בי", "ציניתא", "דבבל", "כי", "מטו", "התם", "אמר", "ליה", "ודאי", "דאמריתו", "הני", "ציניתא", "דבבל", "משני", "אדם", "הראשון", "איתנהו"]

abbrev escorted (setOut arrived : Bool) : Bool := setOut && arrived
abbrev palmsAncient (babylonian sinceAdam : Bool) : Bool := babylonian && sinceAdam

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 3).take 4 = ["לרב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 7).take 6 = ["מפום", "נהרא", "עד", "בי", "ציניתא", "דבבל"]) ∧
    (escorted s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 23).take 4 = ["משני", "אדם", "הראשון", "איתנהו"]) ∧
    (palmsAncient b s = true ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.PalmsOfBabylonSinceAdam

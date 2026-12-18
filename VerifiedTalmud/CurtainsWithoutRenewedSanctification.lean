import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
import VerifiedTalmud.RavinaOnTheFirstSanctification
/-! 16a:12. Test Ravina’s suggestion to Rav Ashi. A privacy purpose suffices for either view. Leave Ravina’s numbered identity open. Limit possible explanations to renewed sanctification and privacy. This is a test of the inference. -/
namespace Talmud.CurtainsWithoutRenewedSanctification
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ממאי", "דלמא", "דכולי", "עלמא", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא", "ומר", "מאי", "דשמיע", "ליה", "קאמר", "ומר", "מאי", "דשמיע", "ליה", "קאמר", "וכי", "תימא", "קלעים", "לר'", "אליעזר", "למה", "לי", "לצניעותא", "בעלמא"]

abbrev consistentReport (lasting privacy : Bool) := !lasting || privacy

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 2 = ["לר'", "אליעזר"]) else
  false

abbrev parallelWords := (words.drop 0).take 34


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (l : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 10 = ["דלמא", "דכולי", "עלמא", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"] ∧
     (words.drop 32).take 2 = ["לצניעותא", "בעלמא"] ∧
     parallelWords = ((Talmud.RavinaOnTheFirstSanctification.words).drop 0).take 34) ∧
    (consistentReport l true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 9 = ["וכי", "תימא", "קלעים", "לר'", "אליעזר", "למה", "לי", "לצניעותא", "בעלמא"]) ∧
    (consistentReport true p = false ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CurtainsWithoutRenewedSanctification

import VerifiedTalmud.Catalog
/-! 42a:10. Locate the title after the verse reference in the question about the judges abstaining from wine. Separate the four-word characterization from the concluding prohibition. -/
namespace Talmud.PrincesAndTheSecretOfTheWorld
open Catalog

def words : List String := ["מצאו", "לו", "זכות", "כו':", "יין", "מאי", "טעמא", "לא", "אמר", "רבי", "אחא", "בר", "חנינא", "אמר", "קרא", "(משלי", "לא,", "ד)", "ולרוזנים", "אי", "שכר", "העוסקין", "ברזו", "של", "עולם", "אל", "ישתכרו:"]

abbrev citedTitle := words[18]?
abbrev gloss := (words.drop 21).take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 9).take 4 = ["רבי", "אחא", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 4).take 4 = ["יין", "מאי", "טעמא", "לא"] ∧
     (words.drop 8).take 5 = ["אמר", "רבי", "אחא", "בר", "חנינא"] ∧
     (words.drop 18).take 3 = ["ולרוזנים", "אי", "שכר"]) ∧
    (citedTitle = some "ולרוזנים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 21).take 6 = ["העוסקין", "ברזו", "של", "עולם", "אל", "ישתכרו:"]) ∧
    (gloss = ["העוסקין","ברזו","של","עולם"] ∧ words.drop 25 = ["אל","ישתכרו:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrincesAndTheSecretOfTheWorld

import VerifiedTalmud.Catalog
/-! 41b:9. The numbers are the day of the month and the month’s length. A witness may err until most of the month has passed. Rabbi Aḥa bar Ḥanina is taken to be the catalog’s Rabbi Aḥa son of Rabbi Ḥanina. The numbers are the day of the month and the month’s length. On the twentieth day of a thirty-day month, most of the month has passed. -/
namespace Talmud.WitnessesErrUntilMostOfTheMonth
open Catalog

def words : List String := ["אחד", "אומר", "כו':", "עד", "כמה", "א\"ר", "אחא", "בר", "חנינא", "אמר", "ר'", "אסי", "אמר", "רבי", "יוחנן", "עד", "רובו", "של", "חודש"]

abbrev mayErr (day len : Nat) : Prop := 2 * day ≤ len

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 6).take 4 = ["אחא", "בר", "חנינא", "אמר"]) else
  if p = «rabbi-assi» then decide ((words.drop 11).take 4 = ["אסי", "אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 4 = ["אסי", "אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (d l : Nat) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 4 = ["עד", "רובו", "של", "חודש"]) ∧
    (l = 30 → d = 3 → mayErr d l) := by
  refine ⟨by decide, ?_⟩
  unfold mayErr
  omega

theorem consequence (d l : Nat) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 4 = ["עד", "רובו", "של", "חודש"]) ∧
    (l = 30 → d = 20 → ¬ mayErr d l) := by
  refine ⟨by decide, ?_⟩
  unfold mayErr
  omega

end Talmud.WitnessesErrUntilMostOfTheMonth

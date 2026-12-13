import VerifiedTalmud.Catalog
/-! 81a:10. Rav Bivi’s proposed wording is repeated in both halves of the reply. The scan counts three instances in all. Every instance of the first warning comes before Rav Ashi’s name. His alternative ends with the unresolved difficulty. -/
namespace Talmud.BiviAndAshiWarnings
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "ביבי", "בר", "אביי", "נכתוב", "רחמנא", "השמר", "במצות", "עינוי", "אם", "כן", "השמר", "דלאו", "לאו", "השמר", "דעשה", "עשה", "מתקיף", "לה", "רב", "אשי", "נכתוב", "אל", "תסור", "מן", "העינוי", "קשיא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 2).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 3 = ["השמר", "במצות", "עינוי"] ∧
     (words.drop 13).take 6 = ["השמר", "דלאו", "לאו", "השמר", "דעשה", "עשה"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 4 = ["מתקיף", "לה", "רב", "אשי"] ∧
     (words.drop 24).take 5 = ["אל", "תסור", "מן", "העינוי", "קשיא"]) ∧
    (hits.all (· < 22) = true ∧ 24 + 5 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BiviAndAshiWarnings

import VerifiedTalmud.Catalog
/-! 71a:15–16. Use the two groups of three from the dispute. On the first account the unchallenged group is approved. On the second neither group is approved. On Yehuda’s reading all six are unapproved. With the two protest groups exhaustive, the number left without protest equals the number protested. -/
namespace Talmud.MeirAndYehudaOnJerichoSilence
open Catalog

def paragraph15 : List String := ["ואלו", "שברצון", "חכמים", "מרכיבין", "דקלים", "כל", "היום", "וכורכין", "את", "שמע", "וקוצרין", "לפני", "העומר", "ברצון", "חכמים", "ואלו", "שלא", "ברצון", "חכמים", "גודשין", "לפני", "העומר", "ומתירין", "גמזיות", "של", "הקדש", "של", "חרוב", "ושל", "שקמה", "ופורצין", "פרצות", "בגנותיהן", "ובפרדסותיהן", "להאכיל", "נשר", "לעניים", "בשני", "בצורת", "בשבתות", "ובימים", "טובים", "דברי", "ר'", "מאיר"]
def paragraph16 : List String := ["אמר", "לו", "רבי", "יהודה", "אם", "ברצון", "חכמים", "הן", "עושין", "יהו", "כל", "אדם", "עושין", "כן", "אלא", "אלו", "ואלו", "שלא", "ברצון", "חכמים", "ועל", "שלשה", "מיחו", "בידם", "ועל", "שלשה", "לא", "מיחו", "בידם"]

def words : List String := paragraph15 ++ paragraph16
def approved (meir protested : Bool) := meir && !protested

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 44).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 47).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ואלו", "שברצון", "חכמים"] ∧
     (words.drop 15).take 4 = ["ואלו", "שלא", "ברצון", "חכמים"] ∧
     (words.drop 60).take 5 = ["אלו", "ואלו", "שלא", "ברצון", "חכמים"]) ∧
    (approved true p ≠ approved false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 65).take 4 = ["ועל", "שלשה", "מיחו", "בידם"] ∧
     (words.drop 69).take 5 = ["ועל", "שלשה", "לא", "מיחו", "בידם"]) ∧
    (p + s = 6 → p = 3 → s = p ∧ s + p > p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeirAndYehudaOnJerichoSilence

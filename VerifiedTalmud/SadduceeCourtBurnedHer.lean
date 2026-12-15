import VerifiedTalmud.Catalog
/-! 52b:4. The first flag marks a priest’s daughter, the second adultery. Such a woman was burned; the reporter is Rabbi Elazar son of Rabbi Tzadok, left unnamed because the catalog cannot yet tell his two entries apart. The first flag marks a ruling by a court, the second a Sadducee court. Rav Yosef says it was a Sadducee court, so its practice sets no precedent. -/
namespace Talmud.SadduceeCourtBurnedHer
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "ברבי", "צדוק", "מעשה", "בבת", "כהן", "שזינתה", "וכו':", "אמר", "רב", "יוסף", "בית", "דין", "של", "צדוקים", "הוה"]

abbrev executedByBurning (priestDaughter adultery : Bool) : Bool := priestDaughter && adultery
abbrev precedent (court sadducee : Bool) : Bool := court && !sadducee

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 4 = ["מעשה", "בבת", "כהן", "שזינתה"]) ∧
    (executedByBurning true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 5 = ["בית", "דין", "של", "צדוקים", "הוה"]) ∧
    (precedent c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SadduceeCourtBurnedHer

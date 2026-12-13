import VerifiedTalmud.Catalog
/-! 63b:8. Code Rav’s stepmother and marriage-settlement readings separately from Rabbi Eliezer’s Sadducees. The second verse alone has two readings in the report. With 3 for an unreported reading and 2 for the Sadducees, the latter interpretation uniquely determines the speaker and verse. -/
namespace Talmud.TwoReadingsOfTheFoolishNation
open Catalog

def words : List String := ["(דברים", "כח,", "לב)", "בניך", "ובנותיך", "נתונים", "לעם", "אחר", "אמר", "רב", "חנן", "בר", "רבא", "אמר", "רב", "זו", "אשת", "האב", "(דברים", "לב,", "כא)", "בגוי", "נבל", "אכעיסם", "אמר", "רב", "חנן", "בר", "רבא", "אמר", "רב", "זו", "אשה", "רעה", "וכתובתה", "מרובה", "רבי", "אליעזר", "אומר", "אלו", "הצדוקים", "וכן", "הוא", "אומר", "(תהלים", "יד,", "א)", "אמר", "נבל", "בלבו", "אין", "אלהים", "וגו'"]

def target (speaker : Person) (second : Bool) : Nat := if speaker = «rav» then (if second then 1 else 0) else if speaker = «rabbi-eliezer-b-hyrcanus» ∧ second then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 1 = ["רב"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 36).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (verse : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 3 = ["זו", "אשת", "האב"] ∧
     (words.drop 31).take 5 = ["זו", "אשה", "רעה", "וכתובתה", "מרובה"] ∧
     (words.drop 39).take 2 = ["אלו", "הצדוקים"]) ∧
    ((target «rav» verse ≠ 3 ∧ target «rabbi-eliezer-b-hyrcanus» verse ≠ 3) ↔ verse = true) := by
  refine ⟨by decide, ?_⟩
  cases verse <;> decide

theorem consequence (p : Person) (verse : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 5 = ["רבי", "אליעזר", "אומר", "אלו", "הצדוקים"]) ∧
    (target p verse = 2 ↔ p = «rabbi-eliezer-b-hyrcanus» ∧ verse = true) := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «rav»
  · subst p
    cases verse <;> decide
  · cases verse <;> simp [target,h]

end Talmud.TwoReadingsOfTheFoolishNation

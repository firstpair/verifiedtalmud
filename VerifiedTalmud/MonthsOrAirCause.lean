import VerifiedTalmud.Catalog
/-! 75a:10. The flags record completed months of gestation, birth into the air, and which view is applied. A true result gives the fat the status of a domestic animal’s fat. Rabbi Shimon ben Lakish requires both months and air. The views part for a full-term fetus still inside the mother. -/
namespace Talmud.MonthsOrAirCause
open Catalog

def words : List String := ["איכא", "דאמרי", "כל", "היכא", "דלא", "כלו", "לו", "חדשיו", "לא", "כלום", "הוא", "כי", "פליגי", "היכא", "דהושיט", "ידו", "למעי", "בהמה", "ותלש", "חלב", "של", "בן", "ט'", "חי", "ואכל", "רבי", "יוחנן", "אמר", "חלבו", "כחלב", "בהמה", "חדשים", "גרמי", "רבי", "שמעון", "בן", "לקיש", "אמר", "חלבו", "כחלב", "חיה", "חדשים", "ואוירא", "גרמי"]

abbrev forbidden (months born lakish : Bool) := months && (!lakish || born)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 34).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 28).take 5 = ["חלבו", "כחלב", "בהמה", "חדשים", "גרמי"]) ∧
    (forbidden m b false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (m b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 6 = ["חלבו", "כחלב", "חיה", "חדשים", "ואוירא", "גרמי"]) ∧
    (forbidden m b true ≠ forbidden m b false ↔ m = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.MonthsOrAirCause

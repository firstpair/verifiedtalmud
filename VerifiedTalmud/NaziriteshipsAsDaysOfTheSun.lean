import VerifiedTalmud.Catalog
/-! 8b:6. The first flag chooses the solar year, the second that he said “naziriteships”. The anonymous baraita counts naziriteships as the days of the solar or lunar year; the definition takes 365 and 354 days. Rabbi requires the word “naziriteships”; otherwise he counts one naziriteship of that length. -/
namespace Talmud.NaziriteshipsAsDaysOfTheSun
open Catalog

def words : List String := ["ומי", "שאני", "ליה", "לרבי", "מנין", "והתניא", "הריני", "נזיר", "כמנין", "ימות", "החמה", "מונה", "נזירות", "כמנין", "ימות", "החמה", "כימי", "הלבנה", "מונה", "כימי", "הלבנה", "רבי", "אומר", "עד", "שיאמר", "נזירות", "עלי", "כמנין", "ימות", "החמה", "וכמנין", "ימות", "הלבנה"]

abbrev naziriteships (solar saidNaziriteships : Bool) : Nat := if saidNaziriteships then (if solar then 365 else 354) else 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 21).take 3 = ["רבי", "אומר", "עד"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 5 = ["מונה", "נזירות", "כמנין", "ימות", "החמה"]) ∧
    (naziriteships true true = 365 ∧ naziriteships false true = 354) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 21).take 6 = ["רבי", "אומר", "עד", "שיאמר", "נזירות", "עלי"]) ∧
    (naziriteships s false = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NaziriteshipsAsDaysOfTheSun

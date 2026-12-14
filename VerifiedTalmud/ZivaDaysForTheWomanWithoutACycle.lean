import VerifiedTalmud.Catalog
/-! 39a:6–7. Rabbi Meir forbids her only in her menstrual days; in the days of ziva she is presumed pure. The second flag marks those days. If she were permitted on some days, divorce would not follow; that is the Gemara’s difficulty, answered by the fear that she will err in her menstrual days. -/
namespace Talmud.ZivaDaysForTheWomanWithoutACycle
open Catalog

def paragraph6 : List String := ["רב", "חסדא", "אמר", "לא", "צריכא", "אלא", "לר\"מ", "דאמר", "אשה", "שאין", "לה", "וסת", "אסורה", "לשמש", "ה\"מ", "בימי", "נדתה", "אבל", "בימי", "זיבתה", "בחזקת", "טהרה", "קיימא"]
def paragraph7 : List String := ["א\"ה", "אמאי", "א\"ר", "מאיר", "יוציא", "ולא", "יחזיר", "עולמית", "דלמא", "אתיא", "לקלקולא", "בימי", "נדה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayCohabit (noFixedCycle zivaDays : Bool) := !noFixedCycle || zivaDays
abbrev mustDivorce (noFixedCycle permittedSomeDays : Bool) := noFixedCycle && !permittedSomeDays

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["רב", "חסדא", "אמר"]) else
  if p = «rabbi-meir» then decide ((words.drop 26).take 2 = ["מאיר", "יוציא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 5 = ["בימי", "זיבתה", "בחזקת", "טהרה", "קיימא"]) ∧
    (mayCohabit n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 27).take 4 = ["יוציא", "ולא", "יחזיר", "עולמית"]) ∧
    (mustDivorce n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ZivaDaysForTheWomanWithoutACycle

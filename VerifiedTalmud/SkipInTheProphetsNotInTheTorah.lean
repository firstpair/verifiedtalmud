import VerifiedTalmud.Catalog
/-! 69b:17–18. The first flag says the reading is from the Prophets, the second that the translator would have to pause while the reader rolls. In the Prophets one may skip. The Gemara’s first answer: in the Torah one may skip only so far that the translator need not pause. The next line challenges this answer. -/
namespace Talmud.SkipInTheProphetsNotInTheTorah
open Catalog

def paragraph17 : List String := ["וקורא", "אחרי", "מות", "ואך", "בעשור", "ורמינהי", "מדלגין", "בנביא", "ואין", "מדלגין", "בתורה"]
def paragraph18 : List String := ["לא", "קשיא", "כאן", "בכדי", "שיפסיק", "התורגמן", "כאן", "בכדי", "שלא", "יפסיק", "התורגמן"]

def words : List String := paragraph17 ++ paragraph18
abbrev maySkip (prophets translatorPauses : Bool) : Bool := prophets || !translatorPauses

theorem textualCase (t : Bool) :
    ((words.drop 6).take 5 = ["מדלגין", "בנביא", "ואין", "מדלגין", "בתורה"]) ∧
    (maySkip true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 13).take 9 = ["כאן", "בכדי", "שיפסיק", "התורגמן", "כאן", "בכדי", "שלא", "יפסיק", "התורגמן"]) ∧
    (maySkip false true = false ∧ maySkip false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkipInTheProphetsNotInTheTorah

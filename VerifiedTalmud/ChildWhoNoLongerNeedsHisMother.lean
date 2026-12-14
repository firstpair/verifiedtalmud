import VerifiedTalmud.Catalog
/-! 82a:17–18. The flags mark which test is used, that his mother still wipes him, and that on waking he calls for her. A child who relieves himself and is not wiped by his mother is obliged in the sukka. A child who wakes and does not keep calling Mother, Mother. -/
namespace Talmud.ChildWhoNoLongerNeedsHisMother
open Catalog

def paragraph17 : List String := ["והוינן", "בה", "ואיזהו", "קטן", "שאין", "צריך", "לאמו", "אמרי", "דבי", "ר'", "ינאי", "כל", "שנפנה", "ואין", "אמו", "מקנחתו"]
def paragraph18 : List String := ["ר\"ש", "בן", "לקיש", "אמר", "כל", "שניעור", "ואינו", "קורא", "אימא", "אימא", "ס\"ד", "גדולים", "נמי", "קרו", "אלא", "אימא", "כל", "שניעור", "משנתו", "ואינו", "קורא", "אימא", "אימא"]

def words : List String := paragraph17 ++ paragraph18
abbrev needsMother (yannaiTest wipedByMother callsMother : Bool) : Bool := if yannaiTest then wipedByMother else callsMother

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 7).take 4 = ["אמרי", "דבי", "ר'", "ינאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 4 = ["ר\"ש", "בן", "לקיש", "אמר"]) else
  false

theorem textualCase (w c : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 5 = ["כל", "שנפנה", "ואין", "אמו", "מקנחתו"]) ∧
    (needsMother true w c = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (w c : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 7 = ["כל", "שניעור", "משנתו", "ואינו", "קורא", "אימא", "אימא"]) ∧
    (needsMother false w c = c ∧ needsMother true true c = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.ChildWhoNoLongerNeedsHisMother

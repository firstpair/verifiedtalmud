import VerifiedTalmud.Catalog
/-! 79b:15–17. The flag marks that the animal is wholly a sheep (a domesticated animal). Rabbi Eliezer, taken as Rabbi Eliezer ben Hyrcanus, does not read “sheep” as “even partly a sheep”, so only a wholly domesticated animal is liable. Counting halves: a domesticated mother gives one half and a domesticated father another. A she-goat mother and a deer father give one half, so the Rabbis’ “obligated” means half the gifts. -/
namespace Talmud.KoyOfAGoatAndADoeForGifts
open Catalog

def paragraph15 : List String := ["במאי", "עסקינן", "אילימא", "בתייש", "הבא", "על", "הצבייה", "וילדה", "בשלמא", "לרבי", "אליעזר", "דפטר", "קסבר", "שה", "ואפילו", "מקצת", "שה", "לא", "אמרינן"]
def paragraph16 : List String := ["אלא", "לרבנן", "נהי", "דקסברי", "שה", "ואפילו", "מקצת", "שה", "בשלמא", "פלגא", "לא", "יהיב", "ליה", "אידך", "פלגא", "לימא", "ליה", "אייתי", "ראייה", "דחוששין", "לזרע", "האב", "ושקול"]
def paragraph17 : List String := ["אלא", "בצבי", "הבא", "על", "התיישה", "וילדה", "בשלמא", "לרבנן", "מאי", "חייב", "בחצי", "מתנות", "אלא", "לרבי", "אליעזר", "ליחייב", "בכולהי", "מתנות"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev liableFor (eliezerView wholeSheep : Bool) : Bool := if eliezerView then wholeSheep else true
abbrev halvesOwed (motherGoat fatherGoat : Bool) : Nat := (if motherGoat then 1 else 0) + (if fatherGoat then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 11 = ["בשלמא", "לרבי", "אליעזר", "דפטר", "קסבר", "שה", "ואפילו", "מקצת", "שה", "לא", "אמרינן"]) ∧
    (liableFor true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 42).take 12 = ["אלא", "בצבי", "הבא", "על", "התיישה", "וילדה", "בשלמא", "לרבנן", "מאי", "חייב", "בחצי", "מתנות"]) ∧
    (halvesOwed true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KoyOfAGoatAndADoeForGifts

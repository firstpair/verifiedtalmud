import VerifiedTalmud.Catalog
/-! 79b:5–6. Count the daughter as the first generation from the he-goat and her son as the next. The flags mark concern for the sire’s seed and the rule that a partial sheep counts. The Rabbis accept both and Rabbi Eliezer neither. -/
namespace Talmud.GoatDeerDescendants
open Catalog

def paragraph5 : List String := ["לעולם", "בתייש", "הבא", "על", "הצבייה", "וילדה", "בת", "ובת", "ילדה", "בן", "וקא", "שחיט", "לה", "ולברה"]
def paragraph6 : List String := ["רבנן", "סברי", "חוששין", "לזרע", "האב", "ושה", "ואפילו", "מקצת", "שה", "ורבי", "אליעזר", "סבר", "אין", "חוששין", "לזרע", "האב", "ושה", "ואפילו", "מקצת", "שה", "לא", "אמרינן"]

def words : List String := paragraph5 ++ paragraph6
abbrev applies (concernForSire partSheepCounts : Bool) := concernForSire && partSheepCounts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 3 = ["ורבי", "אליעזר", "סבר"]) else
  false

theorem textualCase (daughter son : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 9 = ["בתייש", "הבא", "על", "הצבייה", "וילדה", "בת", "ובת", "ילדה", "בן"]) ∧
    (daughter = 1 → son = daughter + 1 → son = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 9 = ["רבנן", "סברי", "חוששין", "לזרע", "האב", "ושה", "ואפילו", "מקצת", "שה"]) ∧
    (applies true true = true ∧ (applies c p = true ↔ c = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.GoatDeerDescendants

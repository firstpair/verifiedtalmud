import VerifiedTalmud.Catalog
/-! 29b:7–8. The flag selects Shmuel. Rav reads Numbers 28:2, Shmuel Exodus 30:12. The first flag selects Shmuel, whose portion mentions shekels; the second marks Rabbi Tavi’s explanation, which Rav’s view needs. -/
namespace Talmud.WhichPortionIsShekalim
open Catalog

def paragraph7 : List String := ["מאי", "פרשת", "שקלים", "רב", "אמר", "(במדבר", "כח,", "ב)", "צו", "את", "בני", "ישראל", "ואמרת", "אליהם", "את", "קרבני", "לחמי", "ושמואל", "אמר", "(שמות", "ל,", "יב)", "כי", "תשא"]
def paragraph8 : List String := ["בשלמא", "למאן", "דאמר", "כי", "תשא", "היינו", "דקרי", "לה", "פרשת", "שקלים", "דכתיב", "בה", "שקלים", "אלא", "למאן", "דאמר", "את", "קרבני", "לחמי", "הכא", "מידי", "שקלים", "כתיבי", "התם", "אין", "טעמא", "מאי", "כדר'", "טבי"]

def words : List String := paragraph7 ++ paragraph8
abbrev verseRef (shmuel : Bool) : Nat × Nat := if shmuel then (30, 12) else (28, 2)
abbrev explained (shmuel tavi : Bool) : Bool := shmuel || tavi

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 6 = ["צו", "את", "בני", "ישראל", "ואמרת", "אליהם"]) ∧
    (verseRef true = (30, 12) ∧ verseRef false = (28, 2)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 3 = ["דכתיב", "בה", "שקלים"]) ∧
    (explained false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhichPortionIsShekalim

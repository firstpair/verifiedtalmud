import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49b:8–9. The count is of the word for labour in the Torah, matched to the categories of labour. The figure comes from the surrounding discussion. The flags mark the verse about Joseph and the verse about the work being sufficient. Rav Yosef’s doubt is which of them belongs to the count. -/
namespace Talmud.FortyLessOneCount
open Catalog

def paragraph8 : List String := ["בעי", "רב", "יוסף", "(בראשית", "לט,", "יא)", "ויבא", "הביתה", "לעשות", "מלאכתו", "ממנינא", "הוא", "או", "לא", "א\"ל", "אביי", "וליתי", "ספר", "תורה", "ולימני", "מי", "לא", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "לא", "זזו", "משם", "עד", "שהביאו", "ספר", "תורה", "ומנאום"]
def paragraph9 : List String := ["אמר", "ליה", "כי", "קא", "מספקא", "לי", "משום", "דכתיב", "(שמות", "לו,", "ז)", "והמלאכה", "היתה", "דים", "ממנינא", "הוא", "והא", "כמאן", "דאמר", "לעשות", "צרכיו", "נכנס"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 23).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «joseph» then decide ((paragraph8.drop 6).take 4 = ["ויבא", "הביתה", "לעשות", "מלאכתו"]) else
  false

theorem textualCase (c : Nat) :
    (participant «joseph» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["ממנינא", "הוא", "או", "לא"]) ∧
    (c + 1 = 40 → c = 39)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (participant «joseph» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 5 = ["והמלאכה", "היתה", "דים", "ממנינא", "הוא"]) ∧
    (a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FortyLessOneCount

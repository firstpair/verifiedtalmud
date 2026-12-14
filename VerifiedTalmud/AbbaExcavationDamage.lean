import VerifiedTalmud.Catalog
/-! 73b:6. For this comparison hold all other conditions fixed. If the digging damages the site, requiring intent for the hole cannot change the exemption. The rules differ only with constructive work undertaken for another purpose. -/
namespace Talmud.AbbaExcavationDamage
open Catalog

def words : List String := ["אמר", "רבי", "אבא", "החופר", "גומא", "בשבת", "ואינו", "צריך", "אלא", "לעפרה", "פטור", "עליה", "ואפילו", "לרבי", "יהודה", "דאמר", "מלאכה", "שאינה", "צריכה", "לגופה", "חייב", "עליה", "ה\"מ", "מתקן", "האי", "מקלקל", "הוא:"]

abbrev broad (repair : Bool) := repair
abbrev narrow (repair intended : Bool) := repair && intended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 1 = ["אבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבי", "אבא", "החופר", "גומא", "בשבת"] ∧
     (words.drop 12).take 3 = ["ואפילו", "לרבי", "יהודה"] ∧
     (words.drop 24).take 3 = ["האי", "מקלקל", "הוא:"]) ∧
    (broad false = narrow false i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r i : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 4 = ["ואינו", "צריך", "אלא", "לעפרה"] ∧
     (words.drop 22).take 2 = ["ה\"מ", "מתקן"]) ∧
    (broad r ≠ narrow r i ↔ r = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.AbbaExcavationDamage

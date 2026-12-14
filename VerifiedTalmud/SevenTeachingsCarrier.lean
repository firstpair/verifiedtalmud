import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:17–18. The same seven teachings were stated before Rav Ḥisda in Sura in the morning and before Rava in Pumbedita in the evening. A true flag means Elijah carried the teachings. The rejection suggests Yosef the demon instead. -/
namespace Talmud.SevenTeachingsCarrier
open Catalog

def paragraph17 : List String := ["תא", "שמע", "הני", "שב", "שמעתא", "דאיתאמרן", "בצפר'", "בשבתא", "קמיה", "דרב", "חסדא", "בסורא", "בהדי", "פניא", "בשבתא", "קמיה", "דרבא", "בפומבדיתא"]
def paragraph18 : List String := ["מאן", "אמרינהו", "לאו", "אליהו", "אמרינהו", "אלמא", "אין", "תחומין", "למעלה", "מעשרה", "לא", "דלמא", "יוסף", "שידא", "אמרינהו"]

def words : List String := paragraph17 ++ paragraph18
abbrev proves (byElijah : Bool) := byElijah

def inPassage (p : Person) : Bool :=
  if p = «yosef-the-demon» then decide ((words.drop 30).take 2 = ["יוסף", "שידא"]) else
  if p = «elijah» then decide ((words.drop 21).take 1 = ["אליהו"]) else
  if p = «rav-chisda» then decide ((words.drop 10).take 1 = ["חסדא"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["דרבא"]) else
  false

theorem textualCase (m e : Nat) :
    (inPassage «yosef-the-demon» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["הני", "שב", "שמעתא", "דאיתאמרן"] ∧
     (words.drop 15).take 3 = ["קמיה", "דרבא", "בפומבדיתא"]) ∧
    (m = 7 → e = m → e = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «yosef-the-demon» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 5 = ["אלמא", "אין", "תחומין", "למעלה", "מעשרה"] ∧
     (words.drop 29).take 4 = ["דלמא", "יוסף", "שידא", "אמרינהו"]) ∧
    (proves e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SevenTeachingsCarrier

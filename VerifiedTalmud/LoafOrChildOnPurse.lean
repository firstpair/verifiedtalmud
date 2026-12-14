import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 142b:14–15. The first flag selects Rav Ashi’s view. The others mark an item left by forgetfulness and the case of a corpse. Rav Ashi limits the device to moving a corpse, whether or not anything was forgotten. -/
namespace Talmud.LoafOrChildOnPurse
open Catalog

def paragraph14 : List String := ["מעות", "שעל", "הכר", "מנער", "וכו':", "א\"ר", "אושעיא", "שכח", "ארנקי", "בחצר", "מניח", "עליה", "ככר", "או", "תינוק", "ומטלטלה", "אמר", "רב", "יצחק", "שכח", "לבינה", "בחצר", "מניח", "עליה", "ככר", "או", "תינוק", "ומטלטלה", "אמר", "רבי", "יהודה", "בר", "שילא", "אמר", "ר'", "אסי", "פעם", "אחת", "שכחו", "דסקיא", "מלאה", "מעות", "בסרטיא", "ובאו", "ושאלו", "את", "ר'", "יוחנן", "ואמר", "להן", "הניחו", "עליה", "ככר", "או", "תינוק", "וטלטלוה"]
def paragraph15 : List String := ["אמר", "מר", "זוטרא", "הלכתא", "ככל", "הני", "שמעתתא", "בשוכח", "רב", "אשי", "אמר", "אפילו", "שכח", "נמי", "[לא]", "ולא", "אמרו", "ככר", "או", "תינוק", "אלא", "למת", "בלבד"]

def words : List String := paragraph14 ++ paragraph15
abbrev permitted (ashi forgot corpse : Bool) := if ashi then corpse else forgot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 6).take 1 = ["אושעיא"]) else
  if p = «rav-yehudah-b-sheila» then decide ((words.drop 30).take 3 = ["יהודה", "בר", "שילא"]) else
  if p = «rabbi-assi» then decide ((words.drop 35).take 1 = ["אסי"]) else
  if p = «mar-zutra» then decide ((words.drop 58).take 1 = ["זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 65).take 1 = ["אשי"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-yehudah-b-sheila» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 9 = ["שכח", "ארנקי", "בחצר", "מניח", "עליה", "ככר", "או", "תינוק", "ומטלטלה"]) ∧
    (permitted false f c = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (f c : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-yehudah-b-sheila» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 71).take 8 = ["ולא", "אמרו", "ככר", "או", "תינוק", "אלא", "למת", "בלבד"]) ∧
    (permitted true f c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.LoafOrChildOnPurse

import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:2. The second flag marks the field itself, as opposed to the deed. Rava bar Yitzḥak reports both cases in Rav’s name. -/
namespace Talmud.TwoDeedsRetraction
open Catalog

def words : List String := ["ת\"ש", "דאמר", "רבא", "בר", "יצחק", "אמר", "רב", "שני", "שטרות", "הן", "זכו", "בשדה", "זו", "לפלוני", "וכתבו", "לו", "את", "השטר", "חוזר", "בשטר", "ואינו", "חוזר", "בשדה", "ע\"מ", "שתכתבו", "לו", "את", "השטר", "חוזר", "בין", "בשטר", "בין", "בשדה"]

abbrev canRetract (conditional field : Bool) := conditional || !field

def inPassage (p : Person) : Bool :=
  if p = «rava-b-yitzhak» then decide ((words.drop 2).take 3 = ["רבא", "בר", "יצחק"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "שני"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 5 = ["חוזר", "בשטר", "ואינו", "חוזר", "בשדה"]) ∧
    (canRetract false f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 5 = ["חוזר", "בין", "בשטר", "בין", "בשדה"]) ∧
    (canRetract true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoDeedsRetraction

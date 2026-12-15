import VerifiedTalmud.Catalog
/-! 38a:5. The flags mark a case after the decree and an intentional act. One source is before the decree and one after; after the decree even the unintentional is penalized. It is no difficulty for Rav Naḥman bar Yitzḥak, but it is for Rabbah and Rav Yosef who rule leniently. -/
namespace Talmud.CookedFoodBeforeAndAfterTheDecree
open Catalog

def words : List String := ["קתני", "מיהא", "תבשיל", "שלא", "בישל", "כל", "צורכו", "בשלמא", "לרב", "נחמן", "בר", "יצחק", "לא", "קשיא", "כאן", "קודם", "גזרה", "כאן", "לאחר", "גזרה", "אלא", "רבה", "ורב", "יוסף", "דאמרי", "להיתירא", "אי", "קודם", "גזרה", "קשיא", "מזיד", "אי", "לאחר", "גזרה", "קשיא", "נמי", "שוגג", "קשיא"]

abbrev penalized (afterDecree intentional : Bool) : Bool := intentional || afterDecree
abbrev resolves (p : Person) : Bool := decide (p = «rav-nahman-b-yitzhak»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 8).take 4 = ["לרב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 21).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 6 = ["כאן", "קודם", "גזרה", "כאן", "לאחר", "גזרה"]) ∧
    (penalized true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 20).take 6 = ["אלא", "רבה", "ורב", "יוסף", "דאמרי", "להיתירא"]) ∧
    (resolves «rav-nahman-b-yitzhak» = true ∧ resolves «rabbah-b-nachmani» = false ∧ resolves «rav-yosef-b-chiyya» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CookedFoodBeforeAndAfterTheDecree

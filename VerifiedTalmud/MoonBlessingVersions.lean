import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42a:4–5. The first flag marks the short form, the second that it is what the women recite. Rav Ashi sets it aside on that ground. Rav Aḥa, who reports it, has namesakes and is not linked. Version 1 is the short blessing and version 2 the long one that follows in the paragraph. -/
namespace Talmud.MoonBlessingVersions
open Catalog

def paragraph4 : List String := ["מרימר", "ומר", "זוטרא", "מכתפי", "(אהדדי)", "ומברכי", "א\"ל", "רב", "אחא", "לרב", "אשי", "במערבא", "מברכי", "ברוך", "מחדש", "חדשים", "אמר", "ליה", "האי", "נשי", "דידן", "נמי", "מברכי"]
def paragraph5 : List String := ["אלא", "כדרב", "יהודה", "דאמר", "רב", "יהודה", "ברוך", "[וכו']", "אשר", "במאמרו", "ברא", "שחקים", "וברוח", "פיו", "כל", "צבאם", "חוק", "וזמן", "נתן", "להם", "שלא", "ישנו", "את", "תפקידם", "ששים", "ושמחים", "לעשות", "רצון", "קונם", "פועלי", "אמת", "שפעולתן", "אמת", "וללבנה", "אמר", "שתתחדש", "עטרת", "תפארת", "לעמוסי", "בטן", "שהן", "עתידין", "להתחדש", "כמותה", "ולפאר", "ליוצרם", "על", "שם", "כבוד", "מלכותו", "ברוך", "אתה", "ה'", "מחדש", "חדשים"]

def words : List String := paragraph4 ++ paragraph5
abbrev adopted (short womenRecite : Bool) := !(short && womenRecite)
abbrev author (version : Nat) : Option Person := if version = 2 then some «rav-yehudah-b-yechezkel» else none

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 0).take 1 = ["מרימר"]) else
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["ומר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["לרב", "אשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 2 = ["כדרב", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 5 = ["במערבא", "מברכי", "ברוך", "מחדש", "חדשים"] ∧
     (words.drop 18).take 5 = ["האי", "נשי", "דידן", "נמי", "מברכי"]) ∧
    (adopted s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 23).take 3 = ["אלא", "כדרב", "יהודה"]) ∧
    (author 2 = some «rav-yehudah-b-yechezkel» ∧ author 1 = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoonBlessingVersions

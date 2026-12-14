import VerifiedTalmud.Catalog
/-! 105b:9. A destructive act is exempt unless it serves a purpose; here the purpose is to put fear into his household. Rav Yehuda, Rav Aḥa bar Yaakov, Rav Sheshet and Rabbi Abba, one each. -/
namespace Talmud.BreakingToInstilFear
open Catalog

def words : List String := ["לא", "צריכא", "דקא", "עביד", "למירמא", "אימתא", "אאינשי", "ביתיה", "כי", "הא", "דרב", "יהודה", "שליף", "מצבייתא", "רב", "אחא", "בר", "יעקב", "תבר", "מאני", "תבירי", "רב", "ששת", "רמי", "לה", "לאמתיה", "מוניני", "ארישא", "רבי", "אבא", "תבר", "נכתמא"]

abbrev liable (destructive forFear : Bool) := !destructive || forFear

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["דרב", "יהודה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 15).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rav-sheshet» then decide ((words.drop 21).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-abba» then decide ((words.drop 28).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 2).take 6 = ["דקא", "עביד", "למירמא", "אימתא", "אאינשי", "ביתיה"]) ∧
    (liable true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 14).take 7 = ["רב", "אחא", "בר", "יעקב", "תבר", "מאני", "תבירי"] ∧
     (words.drop 28).take 4 = ["רבי", "אבא", "תבר", "נכתמא"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BreakingToInstilFear

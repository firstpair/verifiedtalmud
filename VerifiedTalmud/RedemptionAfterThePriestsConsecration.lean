import VerifiedTalmud.Catalog
/-! 26a:8–9. Read the abbreviation as Shimon in this baraita. The field passed to priests and was consecrated again. Both proposed readings deny restoration. True in the first argument permits redemption as a purchased field until Jubilee. The rejected reading would deny even this. -/
namespace Talmud.RedemptionAfterThePriestsConsecration
open Catalog

def paragraph8 : List String := ["ותסברא", "רבי", "יהודה", "ור\"ש", "האי", "עוד", "מאי", "דרשי", "ביה", "אלא", "הכא", "במאי", "עסקינן", "בשדה", "שיצאה", "לכהנים", "והקדישה", "כהן", "ואתו", "בעלים", "למיפרקה"]
def paragraph9 : List String := ["ס\"ד", "אמינא", "לא", "תיפרוק", "שתהא", "לפניו", "כשדה", "מקנה", "ת\"ל", "עוד", "לכמות", "שהיתה", "אינה", "נגאלת", "אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]

def words : List String := paragraph8 ++ paragraph9
abbrev redeem (readingAllowsPurchase ancestral : Bool) := readingAllowsPurchase && !ancestral

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 5 = ["בשדה", "שיצאה", "לכהנים", "והקדישה", "כהן"] ∧
     (words.drop 31).take 4 = ["לכמות", "שהיתה", "אינה", "נגאלת"]) ∧
    (redeem r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 6 = ["אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]) ∧
    (redeem true a ≠ redeem false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RedemptionAfterThePriestsConsecration

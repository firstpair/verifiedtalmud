import VerifiedTalmud.Catalog
/-! 21b:8–9. The Mishnah counts eight; his proposal adds one. A true flag marks Shabbat; a false flag a festival. -/
namespace Talmud.SowingOnTheFestival
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "עולא", "לרב", "נחמן", "ולילקי", "נמי", "משום", "זורע", "ביום", "טוב", "א\"ל", "תנא", "ושייר"]
def paragraph9 : List String := ["א\"ל", "תנא", "קתני", "שמונה", "ואת", "אמרת", "תנא", "ושייר", "אמר", "רבא", "יש", "חילוק", "מלאכות", "בשבת", "ואין", "חילוק", "מלאכות", "ביום", "טוב", "אמר", "ליה", "עדא", "תהא"]

def words : List String := paragraph8 ++ paragraph9
abbrev separateLiabilities (shabbat : Bool) := shabbat

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["לרב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 22).take 3 = ["אמר", "רבא", "יש"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["ולילקי", "נמי", "משום", "זורע", "ביום", "טוב"]) ∧
    (m = 8 → m + 1 = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 9 = ["יש", "חילוק", "מלאכות", "בשבת", "ואין", "חילוק", "מלאכות", "ביום", "טוב"]) ∧
    (separateLiabilities s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SowingOnTheFestival

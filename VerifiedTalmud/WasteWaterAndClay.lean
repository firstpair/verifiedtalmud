import VerifiedTalmud.Catalog
/-! 78a:8–9. A true flag marks clay that is already kneaded, for which the smaller measure of a crucible opening applies. Count rope and reed grass. -/
namespace Talmud.WasteWaterAndClay
open Catalog

def paragraph8 : List String := ["אמר", "מר", "מודים", "חכמים", "לר\"ש", "במוציא", "שופכין", "לרה\"ר", "ששיעורן", "ברביעית:", "שופכין", "למאי", "חזו", "אמר", "רבי", "ירמיה", "לגבל", "בהן", "את", "הטיט", "והתניא", "טיט", "כדי", "לעשות", "בהן", "פי", "כור", "לא", "קשיא", "הא", "דמיגבל", "הא", "דלא", "מיגבל", "לפי", "שאין", "אדם", "טורח", "לגבל", "טיט", "לעשות", "פי", "כור:"]
def paragraph9 : List String := ["מתני׳", "המוציא", "חבל", "כדי", "לעשות", "אוזן", "לקופה", "גמי", "כדי", "לעשות", "תלאי", "לנפה", "ולכברה", "רבי", "יהודה", "אומר", "כדי", "ליטול", "ממנו", "מדת", "מנעל", "לקטן", "נייר", "כדי", "לכתוב", "עליו", "קשר", "מוכסין", "והמוציא", "קשר", "מוכסין", "חייב"]

def words : List String := paragraph8 ++ paragraph9
abbrev measureByQuarter (kneaded : Bool) := !kneaded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 15).take 1 = ["ירמיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 56).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 4 = ["לגבל", "בהן", "את", "הטיט"] ∧
     (words.drop 29).take 5 = ["הא", "דמיגבל", "הא", "דלא", "מיגבל"]) ∧
    (measureByQuarter k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (r g : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 11 = ["חבל", "כדי", "לעשות", "אוזן", "לקופה", "גמי", "כדי", "לעשות", "תלאי", "לנפה", "ולכברה"]) ∧
    (r = 1 → g = 1 → r + g = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WasteWaterAndClay

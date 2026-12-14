import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 72b:1–2. Rabbi Yehuda the Keen says both Houses agree that they do. The first flag marks partitions reaching the ceiling, the second following Beit Shammai. Beit Hillel require one eruv when the partitions do not reach the ceiling; Rabbi Yehuda the Keen’s report supports the version that puts the dispute there and refutes Rav Naḥman’s version about a low divider. -/
namespace Talmud.KeenOnPartitionsToTheCeiling
open Catalog

def paragraph1 : List String := ["מיתיבי", "אמר", "רבי", "יהודה", "הסבר", "לא", "נחלקו", "ב\"ש", "וב\"ה", "על", "מחיצות", "המגיעות", "לתקרה", "שצריכין", "עירוב", "לכל", "חבורה", "וחבורה", "על", "מה", "נחלקו", "על", "מחיצות", "שאין", "מגיעות", "לתקרה", "שבית", "שמאי", "אומרים", "עירוב", "לכל", "חבורה", "וחבורה", "ובית", "הלל", "אומרים", "עירוב", "א'", "לכולן"]
def paragraph2 : List String := ["למאן", "דאמר", "במחיצות", "המגיעות", "לתקרה", "מחלוקת", "תיובתא", "ולמאן", "דאמר", "במחיצות", "שאין", "מגיעות", "לתקרה", "מחלוקת", "סייעתא", "להך", "לישנא", "דאמר", "רב", "נחמן", "מחלוקת", "במסיפס", "תיובתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev separateEruv (reachesCeiling followsShammai : Bool) := reachesCeiling || followsShammai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-the-keen» then decide ((words.drop 2).take 3 = ["רבי", "יהודה", "הסבר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 56).take 4 = ["דאמר", "רב", "נחמן", "מחלוקת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehuda-the-keen» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 9 = ["על", "מחיצות", "המגיעות", "לתקרה", "שצריכין", "עירוב", "לכל", "חבורה", "וחבורה"]) ∧
    (separateEruv true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rabbi-yehuda-the-keen» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 53).take 9 = ["סייעתא", "להך", "לישנא", "דאמר", "רב", "נחמן", "מחלוקת", "במסיפס", "תיובתא"]) ∧
    (separateEruv r s = false ↔ (r = false ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.KeenOnPartitionsToTheCeiling

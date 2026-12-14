import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43b:3. The flags mark the days of Nisan and trees seen in blossom. A thing the soul enjoys and the body does not, which is fragrance. -/
namespace Talmud.BlossomAndFragrance
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "האי", "מאן", "דנפיק", "ביומי", "ניסן", "וחזי", "אילני", "דקא", "מלבלבי", "אומר", "ברוך", "שלא", "חיסר", "בעולמו", "כלום", "וברא", "בו", "בריות", "טובות", "ואילנות", "טובות", "להתנאות", "בהן", "בני", "אדם", "אמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "מנין", "שמברכין", "על", "הריח", "שנאמר", "(תהלים", "קנ,", "ו)", "כל", "הנשמה", "תהלל", "יה", "איזהו", "דבר", "שהנשמה", "נהנית", "ממנו", "ואין", "הגוף", "נהנה", "ממנו", "הוי", "אומר", "זה", "הריח"]

abbrev blossomBlessing (nisan blossoming : Bool) := nisan && blossoming
abbrev isFragrance (soulEnjoys bodyEnjoys : Bool) := soulEnjoys && !bodyEnjoys

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 30).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 33).take 3 = ["אמר", "רב", "מנין"]) else
  false

theorem textualCase (n b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 6 = ["ביומי", "ניסן", "וחזי", "אילני", "דקא", "מלבלבי"]) ∧
    (blossomBlessing n b = true ↔ n = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 7 = ["שהנשמה", "נהנית", "ממנו", "ואין", "הגוף", "נהנה", "ממנו"]) ∧
    (isFragrance s b = true ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.BlossomAndFragrance

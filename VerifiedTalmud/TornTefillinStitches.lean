import VerifiedTalmud.Catalog
/-! 35a:13–15. Let n count the torn stitches, considering only the numbers the ruling names. The flags record that the two tears are aligned and that the tefillin are old. Abaye’s question to Rav Yosef about the meaning of old is not modeled. -/
namespace Talmud.TornTefillinStitches
open Catalog

def paragraph13 : List String := ["אמר", "רב", "הונא", "תפילין", "כל", "זמן", "שפני", "טבלא", "קיימת", "כשירות", "רב", "חסדא", "אמר", "נפסקו", "שתים", "כשירות", "שלש", "פסולות"]
def paragraph14 : List String := ["אמר", "רבא", "הא", "דאמרת", "שתים", "כשירות", "לא", "אמרן", "אלא", "זה", "שלא", "כנגד", "זה", "אבל", "זה", "כנגד", "זה", "פסולות", "וזה", "כנגד", "זה", "נמי", "לא", "אמרן", "אלא", "בחדתתא", "אבל", "בעתיקתא", "לית", "לן", "בה"]
def paragraph15 : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "היכי", "דמיין", "חדתתא", "והיכי", "דמיין", "עתיקתא", "אמר", "ליה", "כל", "היכא", "כי", "מיתלי", "ביה", "בשלחא", "והדר", "חלים", "עתיקתא", "ואידך", "חדתתא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev twoValid (aligned old : Bool) := !aligned || old

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 1 = ["חסדא"]) else
  if p = «rava» then decide ((words.drop 18).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 51).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 53).take 1 = ["יוסף"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 5 = ["נפסקו", "שתים", "כשירות", "שלש", "פסולות"]) ∧
    (n ≤ 2 ↔ ¬ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 27).take 9 = ["זה", "שלא", "כנגד", "זה", "אבל", "זה", "כנגד", "זה", "פסולות"] ∧
     (words.drop 44).take 5 = ["אבל", "בעתיקתא", "לית", "לן", "בה"]) ∧
    (twoValid a o = false ↔ a = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.TornTefillinStitches

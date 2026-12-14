import VerifiedTalmud.Catalog
/-! 88a:1–2. For Rabbi Yehuda the forest verse already includes a blind man, so “without seeing” excludes him: a blind unintentional killer is not exiled. The Tanna Rabbi Yehuda is taken to be Rabbi Yehuda bar Ilai. For Rabbi Meir “without knowledge” already excludes the blind man, so “without seeing” comes to include him: a blind killer is exiled. -/
namespace Talmud.BlindKillerAndTheForest
open Catalog

def paragraph1 : List String := ["אמר", "רבא", "הכא", "מעניניה", "דקרא", "והכא", "מעניניה", "דקרא", "ר'", "יהודה", "סבר", "גבי", "רוצח", "כתיב", "(דברים", "יט,", "ה)", "ואשר", "יבא", "את", "רעהו", "ביער", "כל", "דבר", "מיעל", "ליער", "וסומא", "נמי", "בר", "מיעל", "ליער", "הוא", "ואי", "אמרת", "בלא", "ראות", "לרבות", "את", "הסומא", "מיער", "נפקא", "ליה", "אלא", "שמע", "מינה", "בלא", "ראות", "פרט", "לסומא"]
def paragraph2 : List String := ["רבי", "מאיר", "סבר", "כתיב", "בבלי", "דעת", "כל", "דבר", "מידע", "וסומא", "לאו", "בר", "מידע", "הוא", "ואי", "אמרת", "בלא", "ראות", "פרט", "לסומא", "מבלי", "דעת", "נפקא", "ליה", "אלא", "שמע", "מינה", "בלא", "ראות", "לרבות", "את", "הסומא"]

def words : List String := paragraph1 ++ paragraph2
abbrev exiled (sage : Person) (blind : Bool) : Bool := !blind || decide (sage = «rabbi-meir»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["יהודה", "סבר"]) else
  if p = «rabbi-meir» then decide ((words.drop 49).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 47).take 2 = ["פרט", "לסומא"]) ∧
    (exiled «rabbi-yehudah-b-ilai» true = false ∧ exiled «rabbi-yehudah-b-ilai» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 69).take 4 = ["מבלי", "דעת", "נפקא", "ליה"]) ∧
    (exiled «rabbi-meir» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlindKillerAndTheForest

import VerifiedTalmud.Catalog
/-! 133a:15–16. Record the attribution stated in the paragraph. Rabbi Zeira also reports in Rav’s name. Rav himself is given no further source. -/
namespace Talmud.UnworthyStudentSayings
open Catalog

def paragraph15 : List String := ["דאמר", "רב", "יהודה", "אמר", "רב", "כל", "השונה", "לתלמיד", "שאינו", "הגון", "נופל", "בגיהנם", "שנאמר", "(איוב", "כ,", "כו)", "כל", "חושך", "טמון", "לצפוניו", "תאכלהו", "אש", "לא", "נופח", "ירע", "שריד", "באהלו", "ואין", "שריד", "אלא", "ת\"ח", "שנאמר", "(יואל", "ג,", "ה)", "ובשרידים", "אשר", "ה'", "קורא"]
def paragraph16 : List String := ["אמר", "רבי", "זירא", "אמר", "רב", "כל", "השונה", "לתלמיד", "שאינו", "הגון", "כזורק", "אבן", "למרקוליס", "שנאמר", "(משלי", "כו,", "ח)", "כצרור", "אבן", "במרגמה", "כן", "נותן", "לכסיל", "כבוד", "וכתיב", "(משלי", "יט,", "י)", "לא", "נאוה", "לכסיל", "תענוג:"]

def words : List String := paragraph15 ++ paragraph16
abbrev source (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» ∨ p = «rav-zera» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "כל"]) else
  if p = «rav-zera» then decide ((words.drop 41).take 1 = ["זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 7 = ["כל", "השונה", "לתלמיד", "שאינו", "הגון", "נופל", "בגיהנם"]) ∧
    (source «rav-yehudah-b-yechezkel» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 49).take 3 = ["כזורק", "אבן", "למרקוליס"]) ∧
    (source «rav-zera» = source «rav-yehudah-b-yechezkel» ∧ source «rav» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnworthyStudentSayings

import VerifiedTalmud.Catalog
/-! 29b:16–17. The flag marks a husband who declared her trusted to say he had not come. Rabba bar Rav Huna cites his father in Rav’s name. A true flag marks a married woman and a false flag a betrothed one. -/
namespace Talmud.TrustedNotToHaveCome
open Catalog

def paragraph16 : List String := ["והוינן", "בה", "וניחוש", "שמא", "פייס", "ואמר", "רבה", "בר", "רב", "הונא", "הכי", "אמר", "אבא", "מרי", "משמיה", "דרב", "באומר", "נאמנת", "עלי", "לומר", "שלא", "באתי"]
def paragraph17 : List String := ["איכסיף", "לסוף", "איגלאי", "מילתא", "דארוסה", "הואי", "אמר", "רבא", "אם", "אמרו", "בנשואה", "יאמרו", "בארוסה"]

def words : List String := paragraph16 ++ paragraph17
abbrev concern (trusted : Bool) := !trusted
abbrev applies (married : Bool) := married

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 6).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 14).take 2 = ["משמיה", "דרב"]) else
  if p = «rava» then decide ((words.drop 29).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["באומר", "נאמנת", "עלי", "לומר", "שלא", "באתי"]) ∧
    (concern t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 5 = ["אם", "אמרו", "בנשואה", "יאמרו", "בארוסה"]) ∧
    (applies m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TrustedNotToHaveCome

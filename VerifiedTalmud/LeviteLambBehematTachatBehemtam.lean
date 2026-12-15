import VerifiedTalmud.Catalog
/-! 4b:9–10. Had each animal exempted one, the verse would say “cattle in place of cattle” or “their cattle in place of their cattle”; the mixed form teaches that one exempted many. The flag marks one-for-many; the numbers are lambs and donkeys. The mishna lets him redeem with the same lamb many times; Rabbi Ḥanina explains why: one Levite lamb exempted many Israelite firstborn donkeys. -/
namespace Talmud.LeviteLambBehematTachatBehemtam
open Catalog

def paragraph9 : List String := ["ואימא", "(יונה", "ד,", "יא)", "בהמה", "רבה", "א\"כ", "ליכתוב", "קרא", "או", "בהמה", "תחת", "בהמה", "או", "בהמתם", "תחת", "בהמתם", "מאי", "בהמת", "תחת", "בהמתם", "ש\"מ", "חד", "פטר", "טובא"]
def paragraph10 : List String := ["אמר", "רבא", "אף", "אנן", "נמי", "תנינא", "ופודה", "בו", "פעמים", "הרבה", "ור'", "חנינא", "טעמא", "דמתני'", "מפרש", "והכי", "קאמר", "מאי", "טעמא", "פודה", "בו", "פעמים", "הרבה", "משום", "דשה", "אחד", "של", "בן", "לוי", "פוטר", "כמה", "פטרי", "חמורים", "של", "ישראל"]

def words : List String := paragraph9 ++ paragraph10
abbrev exempts (oneForMany : Bool) (lambs donkeys : Nat) : Bool := if oneForMany then decide (0 < lambs) else decide (donkeys ≤ lambs)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 35).take 2 = ["ור'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 21).take 4 = ["ש\"מ", "חד", "פטר", "טובא"]) ∧
    (exempts true 1 3 = true ∧ exempts false 1 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 31).take 4 = ["ופודה", "בו", "פעמים", "הרבה"]) ∧
    (exempts true 1 5 = true ∧ exempts true 0 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviteLambBehematTachatBehemtam

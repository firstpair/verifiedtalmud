import VerifiedTalmud.Catalog
/-! 109a:3. The flag says whether it is vegetables. Vegetables and beets. -/
namespace Talmud.VegetablesAndBeets
open Catalog

def words : List String := ["מיתיבי", "המקבל", "שדה", "מחבירו", "והגיע", "זמנו", "לצאת", "שמין", "לו", "מאי", "לאו", "שמין", "לו", "בשבח", "שקמה", "לא", "שמין", "לו", "ירקא", "וסילקא"]

abbrev appraised2991 (vegetables : Bool) : Bool := vegetables

theorem textualCase  :
    ((words.drop 1).take 8 = ["המקבל", "שדה", "מחבירו", "והגיע", "זמנו", "לצאת", "שמין", "לו"]) ∧
    (appraised2991 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["לא", "שמין", "לו", "ירקא", "וסילקא"]) ∧
    (appraised2991 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VegetablesAndBeets

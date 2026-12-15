import VerifiedTalmud.Catalog
/-! 84b:14–17. First flag: the burn made a wound; second: Ben Azzai’s view. Rava ascribes the mishna to Ben Azzai, against Rabbi, for whom only a burn that wounds is covered. He reverses the readings of Rabbi and Ben Azzai; on either reading a burn with a wound is paid. -/
namespace Talmud.BurnAndWoundStatedFirst
open Catalog

def paragraph14 : List String := ["צער", "כוואו", "בשפוד", "או", "במסמר", "וכו':", "צער", "שלא", "במקום", "נזק", "משתלם", "מאן", "תנא", "אמר", "רבא", "בן", "עזאי", "היא", "דתניא", "רבי", "אומר", "כויה", "נאמרה", "תחילה", "בן", "עזאי", "אומר", "חבורה", "נאמרה", "תחילה"]
def paragraph15 : List String := ["במאי", "קא", "מיפלגי", "רבי", "סבר", "כויה", "דלית", "בה", "חבורה", "משמע", "כתב", "רחמנא", "חבורה", "לגלויי", "עלה", "דכויה", "דאית", "בה", "חבורה", "אין", "אי", "לא", "לא"]
def paragraph16 : List String := ["ובן", "עזאי", "סבר", "כויה", "דאית", "בה", "חבורה", "משמע", "כתב", "רחמנא", "חבורה", "לגלויי", "עלה", "דכויה", "דלית", "בה", "חבורה"]
def paragraph17 : List String := ["מתקיף", "לה", "רב", "פפא", "אדרבה", "איפכא", "מסתברא", "רבי", "אומר", "כויה", "נאמרה", "תחילה", "סבר", "כויה", "דאית", "בה", "חבורה", "משמע", "כתב", "רחמנא", "חבורה", "לגלויי", "עלה", "דכויה", "דלית", "בה", "חבורה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev paysPain (withWound benAzzaiView : Bool) : Bool := withWound || benAzzaiView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 2 = ["אמר", "רבא"]) else
  if p = «rabi» then decide ((words.drop 19).take 2 = ["רבי", "אומר"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 15).take 2 = ["בן", "עזאי"]) else
  if p = «rav-pappa» then decide ((words.drop 72).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 6).take 12 = ["צער", "שלא", "במקום", "נזק", "משתלם", "מאן", "תנא", "אמר", "רבא", "בן", "עזאי", "היא"]) ∧
    (paysPain false true = true ∧ paysPain false false = false ∧ paysPain true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 70).take 7 = ["מתקיף", "לה", "רב", "פפא", "אדרבה", "איפכא", "מסתברא"]) ∧
    (paysPain true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BurnAndWoundStatedFirst

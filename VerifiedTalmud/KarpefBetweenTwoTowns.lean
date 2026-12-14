import VerifiedTalmud.Catalog
/-! 57a:11–13. The flags are Rabbi Meir’s view and that the space lies between two towns. Rabbi Meir gives every town a karpef; the Sages only between two towns. Measured in thirds of a cubit: two karpefs of seventy and two thirds cubits make 424 thirds, that is 141⅓ cubits, and the middle village joins all three. -/
namespace Talmud.KarpefBetweenTwoTowns
open Catalog

def paragraph11 : List String := ["מתני׳", "נותנין", "קרפף", "לעיר", "דברי", "רבי", "מאיר", "וח\"א", "לא", "אמרו", "קרפף", "אלא", "בין", "שתי", "עיירות", "אם", "יש", "לזו", "שבעים", "אמה", "ושיריים", "ולזו", "שבעים", "אמה", "ושיריים", "עושה", "קרפף", "את", "שתיהן", "להיות", "אחד"]
def paragraph12 : List String := ["וכן", "ג'", "כפרים", "המשולשין", "אם", "יש", "בין", "שנים", "חיצונים", "מאה", "וארבעים", "ואחת", "ושליש", "עשה", "אמצעי", "את", "שלשתן", "להיות", "אחד:"]
def paragraph13 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "רבא", "דאמר", "קרא", "(במדבר", "לה,", "ד)", "מקיר", "העיר", "וחוצה", "אמרה", "תורה", "תן", "חוצה", "ואחר", "כך", "מדוד:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev karpefFor (meir betweenTwoTowns : Bool) : Bool := meir || betweenTwoTowns
abbrev joinedByKarpef (gapThirds : Nat) : Bool := gapThirds ≤ 424

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 54).take 3 = ["אמר", "רבא", "דאמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 6 = ["נותנין", "קרפף", "לעיר", "דברי", "רבי", "מאיר"]) ∧
    (karpefFor true b = true ∧ karpefFor false false = false ∧ karpefFor false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 4 = ["מאה", "וארבעים", "ואחת", "ושליש"]) ∧
    (joinedByKarpef 424 = true ∧ joinedByKarpef 425 = false ∧ 2 * 212 = 424) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KarpefBetweenTwoTowns

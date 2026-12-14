import VerifiedTalmud.Catalog
/-! 97b:9–10. Each flag marks one proposed exclusion. The second is kept even for one who follows Rabbi Neḥemya about a strainer. A true flag marks red wine. Rava answers the question with a verse that speaks of wine when it is red. -/
namespace Talmud.WineFitForLibation
open Catalog

def paragraph9 : List String := ["אלא", "למעוטי", "שריחו", "רע", "ואיבעית", "אימא", "לעולם", "למעוטי", "מגולה", "ואע\"ג", "דעברי'", "במסננת", "כר'", "נחמיה", "אפילו", "הכי", "(מלאכי", "א,", "ח)", "הקריבהו", "נא", "לפחתך", "הירצך", "או", "הישא", "פניך"]
def paragraph10 : List String := ["בעא", "מיניה", "רב", "כהנא", "חמוה", "דרב", "משרשיא", "מרבא", "חמר", "חווריין", "מהו", "אמר", "ליה", "(משלי", "כג,", "לא)", "אל", "תרא", "יין", "כי", "יתאדם:"]

def words : List String := paragraph9 ++ paragraph10
abbrev fit (badSmell uncovered : Bool) := !badSmell && !uncovered
abbrev favored (red : Bool) := red

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 13).take 1 = ["נחמיה"]) else
  if p = «rava» then decide ((words.drop 33).take 1 = ["מרבא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 32).take 1 = ["משרשיא"]) else
  false

theorem textualCase (b u : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 1).take 3 = ["למעוטי", "שריחו", "רע"] ∧
     (words.drop 7).take 2 = ["למעוטי", "מגולה"]) ∧
    (fit b u = true ↔ b = false ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 34).take 3 = ["חמר", "חווריין", "מהו"] ∧
     (words.drop 42).take 5 = ["אל", "תרא", "יין", "כי", "יתאדם:"]) ∧
    (favored r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WineFitForLibation

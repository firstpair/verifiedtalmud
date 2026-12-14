import VerifiedTalmud.Catalog
/-! 98a:3. The flags mark the mountains of Israel yielding fruit and the time without wages or peace. For Rabbi Abba fruit on the mountains is the plainest sign. A second tanna adds the time when there are no wages for man or beast and no peace; that too is a sign, and without either there is none. -/
namespace Talmud.MountainsOfIsraelYieldFruit
open Catalog

def words : List String := ["ואמר", "רבי", "אבא", "אין", "לך", "קץ", "מגולה", "מזה", "שנאמר", "(יחזקאל", "לו,", "ח)", "ואתם", "הרי", "ישראל", "ענפכם", "תתנו", "ופריכם", "תשאו", "לעמי", "ישראל", "וגו'", "רבי", "(אליעזר)", "אומר", "אף", "מזה", "שנאמר", "(זכריה", "ח,", "י)", "כי", "לפני", "הימים", "(האלה)", "[ההם]", "שכר", "האדם", "לא", "נהיה", "ושכר", "הבהמה", "איננה", "וליוצא", "ולבא", "אין", "שלום", "מן", "הצר"]

abbrev endSign (landYields noPeace : Bool) : Bool := landYields || noPeace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 3).take 5 = ["אין", "לך", "קץ", "מגולה", "מזה"]) ∧
    (endSign true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 36).take 4 = ["שכר", "האדם", "לא", "נהיה"]) ∧
    (endSign l true = true ∧ endSign false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MountainsOfIsraelYieldFruit

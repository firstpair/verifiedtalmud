import VerifiedTalmud.Catalog
/-! 2b:27–28. The flags mark that the case is the sister and that we follow Rabbi Yitzḥak. Then karet is singled out to give her karet and not lashes. Rabbi Yitzḥak is left unnamed: this view comes from a baraita, so he is the Tanna, and the catalog entry is for the Amora. The flags mark that each woman is a separate act and that the verse on a menstruating woman supplies the source. With both, an offering is brought for each. -/
namespace Talmud.KaretForTheSisterSingledOut
open Catalog

def paragraph27 : List String := ["ולרבי", "יצחק", "דאמר", "חייבי", "כריתות", "בכלל", "היו", "ולמה", "יצאה", "כרת", "באחותו", "לדונה", "בכרת", "ולא", "במלקות"]
def paragraph28 : List String := ["לחלק", "מנא", "ליה", "נפקא", "ליה", "(ויקרא", "יח,", "יט)", "מואל", "אשה", "בנדת", "טומאתה", "לא", "תקרב", "לחלק", "על", "כל", "אשה", "ואשה"]

def words : List String := paragraph27 ++ paragraph28
abbrev karetOnly (sister yitzhakView : Bool) : Bool := sister && yitzhakView
abbrev separateOfferings (eachWoman niddaVerse : Bool) : Bool := eachWoman && niddaVerse

theorem textualCase (s y : Bool) :
    ((words.drop 3).take 4 = ["חייבי", "כריתות", "בכלל", "היו"]) ∧
    (karetOnly s y = true ↔ s = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

theorem consequence (w n : Bool) :
    ((words.drop 29).take 5 = ["לחלק", "על", "כל", "אשה", "ואשה"]) ∧
    (separateOfferings w n = true ↔ w = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

end Talmud.KaretForTheSisterSingledOut

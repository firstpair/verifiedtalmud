import VerifiedTalmud.Catalog
/-! 104b:13–15. The first flag marks Rabbi Yehuda’s view, the second a vow that specified another kind. The anonymous mishna lets him bring whichever kind he likes. The fine-flour offering, the foremost of the meal offerings. One who specified a kind brings that kind. -/
namespace Talmud.UnspecifiedMealOffering
open Catalog

def paragraph13 : List String := ["מתני׳", "הרי", "עלי", "עשרון", "יביא", "אחד", "עשרונות", "יביא", "שנים", "פירשתי", "ואיני", "יודע", "מה", "פירשתי", "יביא", "ששים", "עשרון"]
def paragraph14 : List String := ["הרי", "עלי", "מנחה", "יביא", "איזו", "שירצה", "רבי", "יהודה", "אומר", "יביא", "מנחת", "הסולת", "שהיא", "מיוחדת", "שבמנחות"]
def paragraph15 : List String := ["מנחה", "או", "מין", "המנחה", "יביא", "אחת", "מנחות", "או", "מין", "מנחות", "יביא", "שתים", "פירשתי", "ואיני", "יודע", "איזה", "מהן", "פירשתי", "יביא", "חמשתן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mustBringFineFlour (followsYehuda specifiedOther : Bool) := followsYehuda && !specifiedOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 6 = ["הרי", "עלי", "מנחה", "יביא", "איזו", "שירצה"]) ∧
    (mustBringFineFlour false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 6 = ["יביא", "מנחת", "הסולת", "שהיא", "מיוחדת", "שבמנחות"]) ∧
    (mustBringFineFlour true false = true ∧ mustBringFineFlour y true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.UnspecifiedMealOffering

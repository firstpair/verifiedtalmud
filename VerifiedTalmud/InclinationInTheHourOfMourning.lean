import VerifiedTalmud.Catalog
/-! 80b:10–11. The first flag marks Abba Shaul’s view, the second the hour of acute mourning. In that hour the inclination to sin is broken, so on his view the concern falls away. The first flag marks the hour of acute mourning, the second the Rabbis’ view. Rabbi Yitzḥak reads Lamentations 3:39 to say the inclination overcomes a man even then, so the Rabbis forbid it. Plain Rabbi Yitzḥak is the Amora rabbi-yitzhak. -/
namespace Talmud.InclinationInTheHourOfMourning
open Catalog

def paragraph10 : List String := ["אפילו", "תימא", "אבא", "שאול", "בשעת", "אנינות", "תביר", "יצריה"]
def paragraph11 : List String := ["ורבנן", "סברי", "לה", "כר'", "יצחק", "דאמר", "רבי", "יצחק", "(איכה", "ג,", "לט)", "מה", "יתאונן", "אדם", "חי", "גבר", "על", "חטאיו", "אפילו", "בשעת", "אנינותו", "של", "אדם", "יצרו", "מתגבר", "עליו", "ואבא", "שאול", "כי", "כתיב", "ההוא", "במתרעם", "על", "מדותיו", "כתיב", "והכי", "קאמר", "מה", "יתרעם", "על", "מדותיו", "וכי", "גבר", "על", "חטאיו", "דיו", "חיים", "שנתתי", "לו"]

def words : List String := paragraph10 ++ paragraph11
abbrev inclinationBroken (abbaShaul mourning : Bool) : Bool := abbaShaul && mourning
abbrev inclinationStrong (mourning rabbis : Bool) : Bool := rabbis || !mourning

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 2).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 14).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 4).take 4 = ["בשעת", "אנינות", "תביר", "יצריה"]) ∧
    (inclinationBroken true m = m ∧ inclinationBroken false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m r : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 26).take 8 = ["אפילו", "בשעת", "אנינותו", "של", "אדם", "יצרו", "מתגבר", "עליו"]) ∧
    (inclinationStrong m true = true ∧ inclinationStrong false r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.InclinationInTheHourOfMourning

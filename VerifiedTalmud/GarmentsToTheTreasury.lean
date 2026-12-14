import VerifiedTalmud.Catalog
/-! 152b:5–6. A true flag marks the wise servants who kept the garments clean. A true flag marks the righteous. -/
namespace Talmud.GarmentsToTheTreasury
open Catalog

def paragraph5 : List String := ["על", "פקחין", "אמר", "ינתנו", "כלי", "לאוצר", "והם", "ילכו", "לבתיהם", "לשלום", "ועל", "טפשין", "אמר", "כלי", "ינתנו", "לכובס", "והן", "יתחבשו", "בבית", "האסורים"]
def paragraph6 : List String := ["אף", "הקב\"ה", "על", "גופן", "של", "צדיקים", "אומר", "(ישעיהו", "נז,", "ב)", "יבא", "שלום", "ינוחו", "על", "משכבותם", "ועל", "נשמתן", "הוא", "אומר", "(שמואל", "א", "כה,", "כט)", "והיתה", "נפש", "אדוני", "צרורה", "בצרור", "החיים", "על", "גופן", "של", "רשעים", "הוא", "אומר", "(ישעיהו", "מח,", "כב)", "אין", "שלום", "אמר", "ה'", "לרשעים", "ועל", "נשמתן", "הוא", "אומר", "(שמואל", "א", "כה,", "כט)", "ואת", "נפש", "אויביך", "יקלענה", "בתוך", "כף", "הקלע"]

def words : List String := paragraph5 ++ paragraph6
abbrev treasury (wise : Bool) := wise
abbrev atRest (righteous : Bool) := righteous

theorem textualCase (w : Bool) :
    ((words.drop 3).take 7 = ["ינתנו", "כלי", "לאוצר", "והם", "ילכו", "לבתיהם", "לשלום"]) ∧
    (treasury w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    ((words.drop 22).take 5 = ["על", "גופן", "של", "צדיקים", "אומר"]) ∧
    (atRest r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GarmentsToTheTreasury

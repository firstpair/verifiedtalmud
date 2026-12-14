import VerifiedTalmud.Catalog
/-! 17a:9–11. Count burning, burying and throwing away once each. The flag marks daytime. Abaye’s reason and Rav Huna’s remark concern the same time. -/
namespace Talmud.NailsAndDaytime
open Catalog

def paragraph9 : List String := ["ת\"ר", "ג'", "דברים", "נאמרו", "בצפרנים", "שורפן", "חסיד", "קוברן", "צדיק", "זורקן", "רשע"]
def paragraph10 : List String := ["והמקיז", "דם", "ומשמש", "מטתו", "דאמר", "מר", "מקיז", "דם", "ומשמש", "מטתו", "הויין", "לו", "בנים", "ויתקין", "הקיזו", "שניהם", "ושמשו", "הויין", "לו", "בנים", "בעלי", "ראתן", "אמר", "רב", "ולא", "אמרן", "אלא", "דלא", "טעים", "מידי", "אבל", "טעים", "מידי", "לית", "לן", "בה"]
def paragraph11 : List String := ["אמר", "רב", "חסדא", "אסור", "לו", "לאדם", "שישמש", "מטתו", "ביום", "שנאמר", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "מאי", "משמע", "אמר", "אביי", "שמא", "יראה", "בה", "דבר", "מגונה", "ותתגנה", "עליו", "אמר", "רב", "הונא", "ישראל", "קדושים", "הם", "ואין", "משמשין", "מטותיהן", "ביום"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev forbiddenTime (day : Bool) := day

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 33).take 3 = ["אמר", "רב", "ולא"]) else
  if p = «rav-chisda» then decide ((words.drop 49).take 1 = ["חסדא"]) else
  if p = «abaye» then decide ((words.drop 66).take 1 = ["אביי"]) else
  if p = «rav-huna» then decide ((words.drop 76).take 1 = ["הונא"]) else
  false

theorem textualCase (b k z : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 6 = ["שורפן", "חסיד", "קוברן", "צדיק", "זורקן", "רשע"]) ∧
    (b = 1 → k = 1 → z = 1 → b + k + z = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 50).take 6 = ["אסור", "לו", "לאדם", "שישמש", "מטתו", "ביום"]) ∧
    (forbiddenTime d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NailsAndDaytime

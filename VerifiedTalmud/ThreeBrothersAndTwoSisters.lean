import VerifiedTalmud.Catalog
/-! 19a:10–11. Three brothers, two of them married to two sisters; after both husbands die, one brother is left facing two widows. The first flag records that a levirate bond counts as marriage, the second that the first husband died first. Only then is the second widow a forbidden wife’s sister, as the objection to Rabbi Shimon argues. -/
namespace Talmud.ThreeBrothersAndTwoSisters
open Catalog

def paragraph10 : List String := ["ועוד", "מתיב", "רב", "אושעיא", "ג'", "אחין", "שנים", "מהן", "נשואין", "שתי", "אחיות", "או", "אשה", "ובתה", "או", "אשה", "ובת", "בתה", "או", "אשה", "ובת", "בנה", "הרי", "אלו", "חולצות", "ולא", "מתייבמות", "ור\"ש", "פוטר"]
def paragraph11 : List String := ["ואי", "ס\"ד", "קסבר", "ר\"ש", "זיקה", "ככנוסה", "דמיא", "לייבם", "לקמייתא", "ותיפטר", "אידך"]

def words : List String := paragraph10 ++ paragraph11
abbrev yibbumFirstFrees (bondIsMarriage firstDiedFirst : Bool) := bondIsMarriage && firstDiedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 3 = ["מתיב", "רב", "אושעיא"]) else
  false

theorem textualCase (b m : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 6).take 5 = ["שנים", "מהן", "נשואין", "שתי", "אחיות"]) ∧
    (b = 3 → m = 2 → b - m = 1 ∧ m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (z f : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 36).take 4 = ["לייבם", "לקמייתא", "ותיפטר", "אידך"]) ∧
    (yibbumFirstFrees z f = true ↔ (z = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases f <;> decide

end Talmud.ThreeBrothersAndTwoSisters

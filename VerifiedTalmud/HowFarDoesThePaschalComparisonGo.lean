import VerifiedTalmud.Catalog
import VerifiedTalmud.WhenTheFestivalOfferingAccompanies
/-! 70a:6, 70a:9, 70a:18. Rav Ḥisda attributes the all-roasted meal to ben Teima. Holding the night of consumption fixed, compare the proposed scopes for the accompanying offering. Use the cited baraita’s flock, male and first-year requirements. Even after fixing the roast, missing any one of these distinguishes its rule from an eating-only comparison. Use the mishna’s accompaniment rule. In purity on a weekday, compare absence of a separate offering due to ample portions with absence on Shabbat. The question whether this was known in advance is left open here. -/
namespace Talmud.HowFarDoesThePaschalComparisonGo
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "לבן", "תימא", "נאכלת", "צלי", "או", "אין", "נאכלת", "צלי", "כי", "אקשיה", "רחמנא", "לפסח", "ללינה", "אבל", "לצלי", "לא", "או", "דילמא", "לא", "שנא"]
def paragraph9 : List String := ["כי", "אקשיה", "רחמנא", "לפסח", "למידי", "דאכילה", "אבל", "לכל", "מילי", "לא", "או", "דילמא", "לא", "שנא"]
def paragraph18 : List String := ["ואלא", "שבא"]
def context70ap7 : List String := ["ת\"ש", "הלילה", "הזה", "כולו", "צלי", "ואמר", "רב", "חסדא", "זו", "דברי", "בן", "תימא", "שמע", "מינה"]
def context70ap10 : List String := ["ת\"ש", "חגיגה", "הבאה", "עם", "הפסח", "הרי", "היא", "כפסח", "באה", "מן", "הצאן", "ואינה", "באה", "מן", "הבקר", "באה", "מן", "הזכרים", "ואינה", "באה", "מן", "הנקבות", "באה", "בת", "שנתה", "ואינה", "באה", "בת", "שתי", "שנים", "ואינה", "נאכלת", "אלא", "ליום", "ולילה", "ואינה", "נאכלת", "אלא", "צלי", "ואינה", "נאכלת", "אלא", "למנויו"]
def context70ap11 : List String := ["מאן", "שמעת", "ליה", "דאית", "ליה", "האי", "סברא", "בן", "תימא", "שמע", "מינה", "כולהו", "מילתא", "בעינן", "ש\"מ"]
def context70ap16 : List String := ["לא", "לעולם", "רבנן", "וכגון", "שבא", "בשבת"]
def context70bp1 : List String := ["במרובה", "מנא", "ידעי"]
def words : List String := paragraph6 ++ paragraph9 ++ paragraph18

open WhenTheFestivalOfferingAccompanies
def permittedMeal (same roast : Bool) := !same || roast
def selected (flock male firstYear : Bool) := flock && male && firstYear

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-tema» then decide ((words.drop 2).take 2 = ["לבן", "תימא"]) else
  if p = «rav-chisda» then decide ((context70ap7.drop 5).take 3 = ["ואמר", "רב", "חסדא"]) else
  false

theorem roast (r : Bool) :
    (inPassage «yehudah-b-tema» = true ∧
     inPassage «rav-chisda» = true ∧
     (context70ap7.drop 1).take 4 = ["הלילה", "הזה", "כולו", "צלי"] ∧
     (words.drop 14).take 4 = ["ללינה", "אבל", "לצלי", "לא"]) ∧
    (permittedMeal false r ≠ permittedMeal true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem animal (f m y : Bool) :
    (inPassage «yehudah-b-tema» = true ∧
     (context70ap10.drop 8).take 17 = ["באה", "מן", "הצאן", "ואינה", "באה", "מן", "הבקר", "באה", "מן", "הזכרים", "ואינה", "באה", "מן", "הנקבות", "באה", "בת", "שנתה"] ∧
     (context70ap11.drop 7).take 7 = ["בן", "תימא", "שמע", "מינה", "כולהו", "מילתא", "בעינן"] ∧
     (words.drop 26).take 6 = ["למידי", "דאכילה", "אבל", "לכל", "מילי", "לא"]) ∧
    ((permittedMeal true true && selected f m y) ≠ permittedMeal true true ↔ f = false ∨ m = false ∨ y = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> cases y <;> decide

theorem cleaver (small : Bool) :
    ((context70ap16.drop 3).take 3 = ["וכגון", "שבא", "בשבת"] ∧
     (context70bp1.drop 0).take 3 = ["במרובה", "מנא", "ידעי"] ∧
     (words.drop 36).take 2 = ["ואלא", "שבא"]) ∧
    (accompanies true true small = accompanies false true small ↔ small = false) := by
  refine ⟨by decide, ?_⟩
  cases small <;> decide

end Talmud.HowFarDoesThePaschalComparisonGo

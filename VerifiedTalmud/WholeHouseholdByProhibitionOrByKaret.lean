import VerifiedTalmud.Catalog
/-! 53a:12–13. The first flag marks Reish Lakish’s view, the second a relative of the woman who received ḥalitza. For Rabbi Yoḥanan the whole household is forbidden by a prohibition only, not karet. For Reish Lakish the whole household is forbidden on pain of karet. -/
namespace Talmud.WholeHouseholdByProhibitionOrByKaret
open Catalog

def paragraph12 : List String := ["בין", "יבם", "אחד", "לשתי", "יבמות", "כו':", "בשלמא", "לרבי", "יוחנן", "דאמר", "כולה", "ביתא", "בלאו", "קאי", "איצטריך", "לאשמועינן", "דאין", "קדושין", "תופסין", "בחייבי", "לאוין"]
def paragraph13 : List String := ["אלא", "לר\"ל", "דאמר", "כולה", "ביתא", "בכרת", "קאי", "איצטריך", "לאשמועינן", "דאין", "קדושין", "תופסין", "בחייבי", "כריתות"]

def words : List String := paragraph12 ++ paragraph13
abbrev karetFor (reishLakish relative : Bool) : Bool := reishLakish && relative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 1 = ["לר\"ל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 4 = ["כולה", "ביתא", "בלאו", "קאי"]) ∧
    (karetFor false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 4 = ["כולה", "ביתא", "בכרת", "קאי"]) ∧
    (karetFor true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WholeHouseholdByProhibitionOrByKaret

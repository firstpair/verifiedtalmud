import VerifiedTalmud.Catalog
/-! 14a:18. Remove the vav in the quoted form to recover the shorter form in the statement. Compare the two written forms of Jerusalem within the same paragraph. The quotation has one fewer yod. -/
namespace Talmud.RavaTrustSpellings
open Catalog

def words : List String := ["איני", "והאמר", "רבא", "לא", "חרבה", "ירושלים", "עד", "שפסקו", "ממנה", "בעלי", "אמנה", "שנאמר", "(ירמיהו", "ה,", "א)", "שוטטו", "בחוצות", "ירושלם", "וראו", "נא", "ודעו", "ובקשו", "ברחובותיה", "אם", "תמצאו", "איש", "אם", "יש", "עושה", "משפט", "מבקש", "אמונה", "ואסלח", "לה", "לא", "קשיא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def report := letters (words.getD 10 "")
def verse := letters (words.getD 31 "")

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["שפסקו", "ממנה", "בעלי", "אמנה"] ∧
     (words.drop 30).take 2 = ["מבקש", "אמונה"]) ∧
    (verse.erase 'ו' = report ∧ verse.length = report.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["לא", "חרבה", "ירושלים"] ∧
     (words.drop 15).take 3 = ["שוטטו", "בחוצות", "ירושלם"]) ∧
    (let city := letters (words.getD 5 ""); let cited := letters (words.getD 17 ""); city.count 'י' = cited.count 'י' + 1 ∧ city.take 5 ++ city.drop 6 = cited) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaTrustSpellings

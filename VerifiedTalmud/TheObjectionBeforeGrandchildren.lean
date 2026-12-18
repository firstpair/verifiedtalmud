import VerifiedTalmud.Catalog
/-! 62a:18. The objection connects 62a:17 to 62b:1. Assume the required children were born and died. Requiring surviving descendants conflicts with Rav Huna’s credit for the births precisely when such descendants are lacking. In the answer at 62b:1 a qualifying descendant fills a missing place. The second flag assumes a descendant of the required kind. -/
namespace Talmud.TheObjectionBeforeGrandchildren
open Catalog

def words : List String := ["מיתיבי"]

def context62ap17 : List String := ["רב", "הונא", "אמר", "קיים", "משום", "דרב", "אסי", "דאמר", "רב", "אסי", "אין", "בן", "דוד", "בא", "עד", "שיכלו", "כל", "נשמות", "שבגוף", "שנאמר", "(ישעיהו", "נז,", "טז)", "כי", "רוח", "מלפני", "יעטוף", "וגו'", "ורבי", "יוחנן", "אמר", "לא", "קיים", "פריה", "ורביה", "לשבת", "יצרה", "בעינן", "והא", "ליכא"]
abbrev credit1756 (originalComplete descendantCompletes : Bool) := originalComplete || descendantCompletes
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context62ap17.drop 0).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 1 = ["מיתיבי"]) ∧
    (credit1756 true g ≠ g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c g : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 1 = ["מיתיבי"]) ∧
    (credit1756 c g ≠ c ↔ c = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

end Talmud.TheObjectionBeforeGrandchildren

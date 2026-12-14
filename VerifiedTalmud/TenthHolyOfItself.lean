import VerifiedTalmud.Catalog
/-! 59a:2–3. The flag records whether the owner named it. Rava holds that it is holy either way. Number the animals by their order of leaving the pen. -/
namespace Talmud.TenthHolyOfItself
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "עשירי", "מאליו", "הוא", "קדוש", "מנא", "ליה", "לרבא", "הא", "אילימא", "מהא", "דתניא", "אין", "לי", "אלא", "שקרא", "שמו", "עשירי", "לא", "קרא", "שמו", "עשירי", "מנין", "ת\"ל", "עשירי", "יהיה", "קדש", "מ\"מ"]
def paragraph3 : List String := ["ודלמא", "עשירי", "הוא", "דלא", "קרייה", "קדש", "קרייה", "אלא", "מהא", "דתניא", "קרא", "לתשיעי", "עשירי", "ויצא", "העשירי", "ולא", "דבר", "התשיעי", "נאכל", "במומו", "והעשירי", "מעשר"]

def words : List String := paragraph2 ++ paragraph3
abbrev tenthHoly (_named : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["רבא", "עשירי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["עשירי", "מאליו", "הוא", "קדוש"] ∧
     (words.drop 19).take 5 = ["לא", "קרא", "שמו", "עשירי", "מנין"]) ∧
    (tenthHoly n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 39).take 12 = ["קרא", "לתשיעי", "עשירי", "ויצא", "העשירי", "ולא", "דבר", "התשיעי", "נאכל", "במומו", "והעשירי", "מעשר"]) ∧
    (n = 9 → n + 1 = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenthHolyOfItself

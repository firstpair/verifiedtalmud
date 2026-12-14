import VerifiedTalmud.Catalog
/-! 133a:10. Count Rava and Rav Safra. The host, Mar Yoḥana son of Rav Ḥana, is recorded under two patronymics and is not modeled. The flags record that the priestly gifts were granted to him and that he wants to eat. -/
namespace Talmud.TongueWithMustard
open Catalog

def words : List String := ["רבא", "ורב", "ספרא", "איקלעו", "לבי", "מר", "יוחנא", "בריה", "דרב", "חנא", "בר", "אדא", "ואמרי", "לה", "לבי", "מר", "יוחנא", "בריה", "דרב", "חנא", "בר", "ביזנא", "עביד", "להו", "עגלא", "תילתא", "א\"ל", "רבא", "לשמעיה", "זכי", "לן", "מתנתא", "דבעינא", "למיכל", "לישנא", "בחרדלא"]

abbrev mayEat (granted wants : Bool) := granted && wants

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "ורב", "ספרא"]) else
  if p = «rav-safra» then decide ((words.drop 1).take 3 = ["ורב", "ספרא", "איקלעו"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 0).take 4 = ["רבא", "ורב", "ספרא", "איקלעו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 29).take 3 = ["זכי", "לן", "מתנתא"]) ∧
    (mayEat g true = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TongueWithMustard

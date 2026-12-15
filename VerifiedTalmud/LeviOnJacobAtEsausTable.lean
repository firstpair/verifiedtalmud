import VerifiedTalmud.Catalog
/-! 41b:10. Rabbi Levi compares it to a guest invited by a host who wants to kill him. The flags mark that the king knows the guest and that the host wants to kill him. The guest says the dish tastes like one at the king’s table; the host reasons that the king knows him, fears, and does not kill him. -/
namespace Talmud.LeviOnJacobAtEsausTable
open Catalog

def words : List String := ["ופליגא", "דרבי", "לוי", "דאמר", "רבי", "לוי", "משל", "של", "יעקב", "ועשו", "למה", "הדבר", "דומה", "לאדם", "שזימן", "את", "חבירו", "והכיר", "בו", "שמבקש", "להורגו", "אמר", "לו", "טעם", "תבשיל", "זה", "שאני", "טועם", "כתבשיל", "שטעמתי", "בבית", "המלך", "אמר", "ידע", "ליה", "מלכא", "מיסתפי", "ולא", "קטיל", "ליה"]

abbrev killed (kingKnows hostWants : Bool) : Bool := hostWants && !kingKnows
abbrev sage : Person := «rabbi-levi»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 4).take 2 = ["רבי", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 14).take 7 = ["שזימן", "את", "חבירו", "והכיר", "בו", "שמבקש", "להורגו"]) ∧
    (sage = «rabbi-levi» ∧ killed false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 33).take 7 = ["ידע", "ליה", "מלכא", "מיסתפי", "ולא", "קטיל", "ליה"]) ∧
    (killed true true = false ∧ killed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviOnJacobAtEsausTable

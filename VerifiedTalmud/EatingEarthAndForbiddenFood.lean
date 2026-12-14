import VerifiedTalmud.Catalog
/-! 24a:5–6. The second flag marks something fit to eat. The second flag marks food that is forbidden. Rav Mari, who cites the mishna, is not linked because of namesakes. -/
namespace Talmud.EatingEarthAndForbiddenFood
open Catalog

def paragraph5 : List String := ["אלא", "כדרבא", "דאמר", "רבא", "שבועה", "שלא", "אוכל", "ואכל", "עפר", "פטור"]
def paragraph6 : List String := ["אמר", "רב", "מרי", "אף", "אנן", "נמי", "תנינא", "קונם", "אשתי", "נהנית", "לי", "אם", "אכלתי", "היום", "ואכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "הרי", "אשתו", "אסורה", "לו"]

def words : List String := paragraph5 ++ paragraph6
abbrev liable (ate edible : Bool) := ate && edible
abbrev countsAsEating (edible forbidden : Bool) := edible

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 3 = ["דאמר", "רבא", "שבועה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 6 = ["שבועה", "שלא", "אוכל", "ואכל", "עפר", "פטור"]) ∧
    (liable true e = false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 9 = ["ואכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "הרי", "אשתו", "אסורה", "לו"]) ∧
    (countsAsEating true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EatingEarthAndForbiddenFood

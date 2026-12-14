import VerifiedTalmud.Catalog
/-! 46a:22–23. The flags mark a consecration he understood and his eating of the item. Whoever can utter a vow clearly is also bound by “he shall not break his word”. The flags mark that capacity and a vow made. -/
namespace Talmud.MinorWhoConsecratedAndAte
open Catalog

def paragraph22 : List String := ["אמר", "רב", "הונא", "הקדיש", "ואכל", "לוקה"]
def paragraph23 : List String := ["שנאמר", "(במדבר", "ו׳:ב׳", ")", "איש", "כי", "יפליא", "לנדור", "(במדבר", "ל,", "ג)", "ולא", "יחל", "דברו", "כל", "שישנו", "בהפלאה", "ישנו", "בבל", "יחל", "וכל", "שאינו", "בהפלאה", "אינו", "בבל", "יחל"]

def words : List String := paragraph22 ++ paragraph23
abbrev flogged (consecratedKnowingly ate : Bool) := consecratedKnowingly && ate
abbrev boundByDoNotBreak (canUtterVow vowed : Bool) := canUtterVow && vowed

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["אמר", "רב", "הונא", "הקדיש"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 3 = ["הקדיש", "ואכל", "לוקה"]) ∧
    (flogged c a = true ↔ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 20).take 6 = ["כל", "שישנו", "בהפלאה", "ישנו", "בבל", "יחל"]) ∧
    (boundByDoNotBreak u true = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.MinorWhoConsecratedAndAte

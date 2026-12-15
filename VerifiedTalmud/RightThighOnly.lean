import VerifiedTalmud.Catalog
/-! 91a:12–14. “The thigh” with the definite article is the outstanding one, the right; under his view the left is permitted, under the Rabbis’ both are forbidden. The angel wrestled like one embracing another, whose hand reaches the other’s right thigh; the Rabbis still forbid both. ריב"ל is Rabbi Yehoshua ben Levi. -/
namespace Talmud.RightThighOnly
open Catalog

def paragraph12 : List String := ["וטעמא", "מאי", "אמר", "רבא", "אמר", "קרא", "הירך", "המיומנת", "שבירך"]
def paragraph13 : List String := ["ורבנן", "ההוא", "דפשיט", "איסוריה", "בכוליה", "ירך", "לאפוקי", "חיצון", "דלא"]
def paragraph14 : List String := ["וריב\"ל", "אמר", "אמר", "קרא", "(בראשית", "לב,", "כו)", "בהאבקו", "עמו", "כאדם", "שחובק", "את", "חבירו", "וידו", "מגעת", "לכף", "ימינו", "של", "חבירו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev forbidden (rightThigh yehudaView : Bool) : Bool := rightThigh || !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 18).take 1 = ["וריב\"ל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 6).take 3 = ["הירך", "המיומנת", "שבירך"]) ∧
    (forbidden true y = true ∧ forbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 31).take 6 = ["וידו", "מגעת", "לכף", "ימינו", "של", "חבירו"]) ∧
    (forbidden false false = true ∧ forbidden r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RightThighOnly

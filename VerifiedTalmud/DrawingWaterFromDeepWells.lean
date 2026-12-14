import VerifiedTalmud.Catalog
/-! 7a:4–5. The flags mark the same word in both verses and that the other verse speaks of sacred food. Rava calls Rebbi one who draws water from deep wells, for deriving the impurity of sacred things from the word “unclean animal”. The same flags. “Unclean animal” occurs here and there; as there it is the impurity of sacred food, so here. -/
namespace Talmud.DrawingWaterFromDeepWells
open Catalog

def paragraph4 : List String := ["קרי", "רבא", "עליה", "דרבי", "דולה", "מים", "מבורות", "עמוקים"]
def paragraph5 : List String := ["דתניא", "רבי", "אומר", "אקרא", "אני", "חיה", "בהמה", "למה", "נאמרה", "נאמר", "כאן", "(ויקרא", "ה,", "ב)", "בהמה", "טמאה", "ונאמר", "להלן", "(ויקרא", "ז,", "כא)", "בהמה", "טמאה", "מה", "להלן", "טומאת", "קודש", "אף", "כאן", "טומאת", "קודש"]

def words : List String := paragraph4 ++ paragraph5
abbrev sacredImpurity (sameWordBoth thereSacred : Bool) := sameWordBoth && thereSacred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["קרי", "רבא", "עליה", "דרבי"]) else
  if p = «rabi» then decide ((words.drop 9).take 3 = ["רבי", "אומר", "אקרא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 4 = ["דולה", "מים", "מבורות", "עמוקים"]) ∧
    (sacredImpurity true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 31).take 4 = ["מה", "להלן", "טומאת", "קודש"]) ∧
    (sacredImpurity true true = true ∧ sacredImpurity false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DrawingWaterFromDeepWells

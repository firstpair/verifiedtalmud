import VerifiedTalmud.Catalog
/-! 4a:6–7. The flags mark something already prohibited and Rabbi Shimon’s view. He holds that a second prohibition does not take effect on it. Rabbi Shimon, written ר"ש in a baraita, is taken to be Rabbi Shimon bar Yoḥai. The flags mark a carcass and Rabbi Shimon’s view. He exempts him, since the Yom Kippur prohibition does not take hold of food already forbidden. -/
namespace Talmud.NoProhibitionOnAProhibition
open Catalog

def paragraph6 : List String := ["איבעית", "אימא", "ר\"ש", "לית", "ליה", "איסור", "חל", "על", "איסור"]
def paragraph7 : List String := ["דתניא", "ר\"ש", "אומר", "האוכל", "נבילה", "ביום", "הכפורים", "פטור"]

def words : List String := paragraph6 ++ paragraph7
abbrev secondTakesEffect (prohibited rsView : Bool) := !(prohibited && rsView)
abbrev karetForYK (carcass rsView : Bool) := !(carcass && rsView)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 6 = ["לית", "ליה", "איסור", "חל", "על", "איסור"]) ∧
    (secondTakesEffect true true = false ∧ secondTakesEffect false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["האוכל", "נבילה", "ביום", "הכפורים", "פטור"]) ∧
    (karetForYK true true = false ∧ karetForYK false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.NoProhibitionOnAProhibition

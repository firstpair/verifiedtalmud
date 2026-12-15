import VerifiedTalmud.Catalog
/-! 14b:2–3. First flag: a non-priest conveyed the blood; second: a verse shows it is valid. Rav Ḥisda cited a verse, so if it applies the offering is not disqualified. First flag: the non-priests only served as a bench; second: they moved with the blood. Standing still as a bench is not conveying. -/
namespace Talmud.RavHisdasVerseAndTheHumanBench
open Catalog

def paragraph2 : List String := ["והא", "רב", "חסדא", "קרא", "קאמר"]
def paragraph3 : List String := ["דעביד", "מעשה", "אצטבא"]

def words : List String := paragraph2 ++ paragraph3
abbrev disqualified (nonPriestConveys verseAllows : Bool) : Bool := nonPriestConveys && !verseAllows
abbrev conveyance (bench moved : Bool) : Bool := moved && !bench

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["והא", "רב", "חסדא", "קרא", "קאמר"]) ∧
    (disqualified true false = true ∧ disqualified n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 3 = ["דעביד", "מעשה", "אצטבא"]) ∧
    (conveyance true m = false ∧ conveyance false true = true ∧ conveyance false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavHisdasVerseAndTheHumanBench

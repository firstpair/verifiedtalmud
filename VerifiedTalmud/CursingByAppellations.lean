import VerifiedTalmud.Catalog
/-! 35a:19–20. Rabbi Meir holds him liable, the Rabbis exempt him; the first flag marks Rabbi Meir’s view, the second a curse by an appellation rather than the ineffable name. Yes: with an appellation, liability depends on whose view is followed. ר"מ is Rabbi Meir. -/
namespace Talmud.CursingByAppellations
open Catalog

def paragraph19 : List String := ["המקלל", "בכולן", "חייב", "דברי", "ר\"מ", "וחכמים", "פוטרין"]
def paragraph20 : List String := ["המקלל", "אביו", "ואמו", "בכולן", "חייב", "דברי", "ר\"מ", "וחכמים", "פוטרין"]

def words : List String := paragraph19 ++ paragraph20
abbrev liable (meirView byAppellation : Bool) : Bool := meirView || !byAppellation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["המקלל", "בכולן", "חייב"]) ∧
    (liable true a = true ∧ liable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 5 = ["המקלל", "אביו", "ואמו", "בכולן", "חייב"]) ∧
    (liable m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CursingByAppellations

import VerifiedTalmud.Catalog
/-! 51b:21–22. The first flag marks the verse’s “daughter … and the daughter”, the second the case of priests’ daughters. Rabbi Akiva learns it from “they offer … and they shall be holy”, which covers the priests themselves. The first flag marks the extra “daughter”, the second daughters. Rabbi Yishmael says that verse would cover the priests but not their daughters, so the extra word is needed for them. -/
namespace Talmud.HolinessOfThePriestsDaughters
open Catalog

def paragraph21 : List String := ["ורבי", "עקיבא", "(ויקרא", "כא,", "ו)", "מוהם", "מקריבים", "והיו", "קדש", "נפקא"]
def paragraph22 : List String := ["ור'", "ישמעאל", "אי", "מההיא", "הוה", "אמינא", "ה\"מ", "אינהו", "אבל", "בנותיהן", "לא", "קמ\"ל"]

def words : List String := paragraph21 ++ paragraph22
abbrev covered (bothDaughterWords daughters : Bool) : Bool := !daughters || bothDaughterWords

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ורבי", "עקיבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 10).take 3 = ["ור'", "ישמעאל", "אי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 4 = ["מקריבים", "והיו", "קדש", "נפקא"]) ∧
    (covered b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 3 = ["אבל", "בנותיהן", "לא"]) ∧
    (covered false true = false ∧ covered true true = true ∧ covered x false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.HolinessOfThePriestsDaughters

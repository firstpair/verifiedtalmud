import VerifiedTalmud.Catalog
/-! 16b:8. In the cited exchange either New Moon or Shabbat explains the visit. The test records the occasions invoked in the question. The Festival obligation is the stated teaching. Its application does not depend on either of the two occasions in the proof text coinciding with it. -/
namespace Talmud.YitzhaksInferenceFromTheVisit
open Catalog

def words : List String := ["וא\"ר", "יצחק", "חייב", "אדם", "להקביל", "פני", "רבו", "ברגל", "שנאמר", "(מלכים", "ב", "ד,", "כג)", "מדוע", "את", "הולכת", "אליו", "היום", "לא", "חדש", "ולא", "שבת", "מכלל", "דבחדש", "ושבת", "איבעי", "לה", "למיזל"]

abbrev expected (newMoon sabbath : Bool) := newMoon || sabbath
abbrev visit (festival newMoon sabbath : Bool) := festival || expected newMoon sabbath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 2 = ["וא\"ר", "יצחק"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 18).take 4 = ["לא", "חדש", "ולא", "שבת"] ∧
     (words.drop 22).take 6 = ["מכלל", "דבחדש", "ושבת", "איבעי", "לה", "למיזל"]) ∧
    (expected n true = true ∧ expected true n = true ∧ expected false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 6 = ["חייב", "אדם", "להקביל", "פני", "רבו", "ברגל"]) ∧
    (visit true n s = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.YitzhaksInferenceFromTheVisit

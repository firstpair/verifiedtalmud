import VerifiedTalmud.Catalog
/-! 9b:1. The first flag selects between the two tests that Rabbi Zeira and Rabbi Shmuel bar Rav Yitzḥak give. The passage does not say which of them holds which. She counts as elderly on the test of offence and not on the test of embarrassment. -/
namespace Talmud.CalledMotherUnashamed
open Catalog

def words : List String := ["כל", "שקורין", "לה", "אמא", "אמא", "ואינה", "בושה", "ר'", "זירא", "ור'", "שמואל", "בר", "רב", "יצחק", "חד", "אמר", "כל", "שאינה", "מקפדת", "וחד", "אמר", "כל", "שאינה", "בושה", "מאי", "בינייהו", "איכא", "בינייהו", "בושה", "ואינה", "מקפדת"]

abbrev elderly (byOffenceTest embarrassed takesOffence : Bool) := if byOffenceTest then !takesOffence else !embarrassed

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 8).take 1 = ["זירא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 10).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase (e o : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 0).take 7 = ["כל", "שקורין", "לה", "אמא", "אמא", "ואינה", "בושה"]) ∧
    (elderly false e o = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 26).take 5 = ["איכא", "בינייהו", "בושה", "ואינה", "מקפדת"]) ∧
    (elderly t true false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CalledMotherUnashamed

import VerifiedTalmud.Catalog
/-! 75a:1. Rabba and Rabbi Zeira jointly introduce this answer at the end of 74b. Both anchors refer to their shared answer. The damage precedes an intentional human act. The workers lengthen the tear so that they can sew it inconspicuously. The model tracks the planned sequence in this example only. -/
namespace Talmud.LengtheningTheTearForRepair
open Catalog

def words : List String := ["שכן", "יריעה", "שנפל", "בה", "דרנא", "קורעין", "בה", "ותופרין", "אותה"]

abbrev plan853 (enlarge sew : Bool) := enlarge && sew
abbrev example853 (worm enlarge sew : Bool) := worm && plan853 enlarge sew

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["שכן", "יריעה"]) else
  if p = «rav-zera» then decide ((words.drop 2).take 3 = ["שנפל", "בה", "דרנא"]) else
  false

theorem textualCase (sew : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 5 = ["שכן", "יריעה", "שנפל", "בה", "דרנא"]) ∧
    (example853 true false sew = false) := by
  refine ⟨by decide, ?_⟩
  cases sew <;> decide

theorem consequence (enlarge sew : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 4 = ["קורעין", "בה", "ותופרין", "אותה"]) ∧
    (example853 true enlarge sew = true ↔ enlarge = true ∧ sew = true) := by
  refine ⟨by decide, ?_⟩
  cases enlarge <;> cases sew <;> decide

end Talmud.LengtheningTheTearForRepair

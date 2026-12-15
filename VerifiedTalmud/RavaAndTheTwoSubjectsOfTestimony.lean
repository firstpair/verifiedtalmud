import VerifiedTalmud.Catalog
/-! 9b:9. The attribution continues at Sanhedrin 10a paragraph 1. Treat the husband as related to his wife and unrelated to the other subject. Assume another competent witness when the flag is true. Test only the combination Rava introduces. With no independent witness neither subject has a qualifying pair. -/
namespace Talmud.RavaAndTheTwoSubjectsOfTestimony
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev joins (related independent : Bool) := !related && independent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (joins false w ≠ joins true w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (joins r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavaAndTheTwoSubjectsOfTestimony

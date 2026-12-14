import VerifiedTalmud.Catalog
/-! 29b:21. The first flag marks that Abaye’s scribes knew it, the second that Rava’s did. The Gemara’s inference that professional scribes know the law needs both answers. The flags are as before. With Rava’s scribes aware, the inference rests on whether Abaye’s scribes knew as well. -/
namespace Talmud.ScribesOfAbayeAndRava
open Catalog

def words : List String := ["שאילינהו", "לספרי", "דאביי", "וידעי", "לספרי", "דרבא", "וידעי"]

abbrev bothAware (abayeScribesKnew ravaScribesKnew : Bool) := abayeScribesKnew && ravaScribesKnew

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["לספרי", "דאביי"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["לספרי", "דרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["שאילינהו", "לספרי", "דאביי", "וידעי"]) ∧
    (bothAware true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["לספרי", "דרבא", "וידעי"]) ∧
    (bothAware a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ScribesOfAbayeAndRava

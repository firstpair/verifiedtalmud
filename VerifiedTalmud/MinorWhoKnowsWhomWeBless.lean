import VerifiedTalmud.Catalog
/-! 48a:2. The halakha follows Rav Naḥman: a minor who knows to Whom one blesses is counted; an adult always is. The first flag marks a minor, the second knowledge of the One blessed. The halakha follows none of the other statements, so a minor without that knowledge is not counted. -/
namespace Talmud.MinorWhoKnowsWhomWeBless
open Catalog

def words : List String := ["ולית", "הלכתא", "ככל", "הני", "שמעתתא", "אלא", "כי", "הא", "דאמר", "רב", "נחמן", "קטן", "היודע", "למי", "מברכין", "מזמנין", "עליו"]

abbrev counted (minor knowsWhom : Bool) : Bool := !minor || knowsWhom

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 6 = ["קטן", "היודע", "למי", "מברכין", "מזמנין", "עליו"]) ∧
    (counted true true = true ∧ counted false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["ולית", "הלכתא", "ככל", "הני", "שמעתתא"]) ∧
    (counted true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorWhoKnowsWhomWeBless

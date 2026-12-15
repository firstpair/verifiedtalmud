import VerifiedTalmud.Catalog
/-! 48a:16. The market setting and relative positions are all this fragment supplies. Rava represents the plural group. Use the two explicitly named participants only. The next page’s report is outside the assigned span. -/
namespace Talmud.RavaReportsWalkingBehindRavNahman
open Catalog

def words : List String := ["אמר", "רבא", "כי", "הוה", "מסגינן", "בתריה", "דרב", "נחמן", "בשוקא"]

inductive Place where | ahead | behind deriving DecidableEq
abbrev walker (p : Place) := match p with | .ahead => «rav-nachman-b-yaakov» | .behind => «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 9 = ["אמר", "רבא", "כי", "הוה", "מסגינן", "בתריה", "דרב", "נחמן", "בשוקא"]) ∧
    (walker .behind = «rava» ∧ walker .ahead = «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Place) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 3 = ["בתריה", "דרב", "נחמן"]) ∧
    (walker p = «rav-nachman-b-yaakov» ↔ p = .ahead) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavaReportsWalkingBehindRavNahman

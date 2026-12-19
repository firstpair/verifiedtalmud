import VerifiedTalmud.Catalog
/-! 139a:17–18. Rabbi Ḥiyya’s teaching concerns provision for younger daughters. Assume a public provision and an unpublicized oral loan. They fail the comparison on notice. The reply suggests that marriage provision attracts publicity. Matching publicity removes only this objection to the analogy. -/
namespace Talmud.PublicityOfMarriageProvision
open Catalog

def paragraph17 : List String := ["איני", "והא", "תני", "ר'", "חייא", "נשאו", "גדולות", "לבעל", "ישאו", "קטנות", "מבעל"]
def paragraph18 : List String := ["דלמא", "שאני", "פרנסה", "דאית", "לה", "קלא"]

def words : List String := paragraph17 ++ paragraph18
def canInfer (publicProvision publicLoan : Bool) : Bool := publicProvision == publicLoan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 6 = ["נשאו", "גדולות", "לבעל", "ישאו", "קטנות", "מבעל"]) ∧
    (canInfer true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (publicProvision publicLoan : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 11).take 6 = ["דלמא", "שאני", "פרנסה", "דאית", "לה", "קלא"]) ∧
    (canInfer publicProvision publicLoan = true ↔ publicProvision = publicLoan) := by
  refine ⟨by decide, ?_⟩
  cases publicProvision <;> cases publicLoan <;> decide

end Talmud.PublicityOfMarriageProvision

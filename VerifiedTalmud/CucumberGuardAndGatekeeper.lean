import VerifiedTalmud.Catalog
/-! 85b:10–11. Injury 0 is a severed hand, 1 a broken leg, 2 a blinded eye, 3 deafness; work 1 is guarding cucumbers, 2 guarding a door, 3 turning a millstone. After paying for the limb, lost work is assessed at the work he can still do. If he made him deaf he pays his whole value, and no further work is assessed. -/
namespace Talmud.CucumberGuardAndGatekeeper
open Catalog

def paragraph10 : List String := ["אמר", "רבא", "קטע", "את", "ידו", "נותן", "לו", "דמי", "ידו", "ושבת", "רואין", "אותו", "כאילו", "הוא", "שומר", "קישואין", "שיבר", "את", "רגלו", "נותן", "לו", "דמי", "רגלו", "ושבת", "רואין", "אותו", "כאילו", "הוא", "שומר", "את", "הפתח"]
def paragraph11 : List String := ["סימא", "את", "עינו", "נותן", "לו", "דמי", "עינו", "ושבת", "רואין", "אותו", "כאילו", "הוא", "מטחינו", "בריחים", "חירשו", "נותן", "לו", "דמי", "כולו"]

def words : List String := paragraph10 ++ paragraph11
abbrev laterWork (injury : Nat) : Nat := if injury ≤ 2 then injury + 1 else 0
abbrev pays (injury wholeValue limbValue : Nat) : Nat := if injury = 3 then wholeValue else limbValue

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["קטע", "את", "ידו", "נותן", "לו", "דמי", "ידו"]) ∧
    (laterWork 0 = 1 ∧ laterWork 1 = 2 ∧ laterWork 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w l : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 45).take 5 = ["חירשו", "נותן", "לו", "דמי", "כולו"]) ∧
    (pays 3 w l = w ∧ laterWork 3 = 0) := by
  refine ⟨by decide, ?_⟩
  simp [pays, laterWork]

end Talmud.CucumberGuardAndGatekeeper

import VerifiedTalmud.Catalog
/-! 35a:3. Rav Ḥananel citing Rav names the base (titora); Abaye adds the passage for the strap (ma’barta) and the letter shin. One each makes three. The flags mark that they have the base and the passage for the strap; both are required as Sinai traditions. -/
namespace Talmud.LawsGivenToMosesForTefillin
open Catalog

def words : List String := ["ואמר", "רב", "חננאל", "אמר", "רב", "תיתורא", "דתפילין", "הלכה", "למשה", "מסיני", "אמר", "אביי", "מעברתא", "דתפילין", "הלכה", "למשה", "מסיני", "ואמר", "אביי", "שי\"ן", "של", "תפילין", "הלכה", "למשה", "מסיני"]

abbrev sinaiRules (titora passage shin : Nat) : Nat := titora + passage + shin
abbrev validTefillin (hasTitora hasPassage : Bool) : Bool := hasTitora && hasPassage

def inPassage (p : Person) : Bool :=
  if p = «rav-chananel» then decide ((words.drop 2).take 1 = ["חננאל"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["רב", "תיתורא"]) else
  if p = «abaye» then decide ((words.drop 10).take 3 = ["אמר", "אביי", "מעברתא"]) else
  false

theorem textualCase (t p s : Nat) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 2 = ["תיתורא", "דתפילין"]) ∧
    (t = 1 → p = 1 → s = 1 → sinaiRules t p s = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sinaiRules
  omega

theorem consequence (t p : Bool) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 2 = ["מעברתא", "דתפילין"]) ∧
    (validTefillin t p = true ↔ t = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.LawsGivenToMosesForTefillin

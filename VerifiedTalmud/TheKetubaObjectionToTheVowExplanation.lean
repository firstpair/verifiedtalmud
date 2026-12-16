import VerifiedTalmud.Catalog
/-! 52a:7. The preceding explanation attributes the vow to the woman on Rabbi Yehoshua’s view. The question challenges combining that explanation with payment. This tests when the stated objection arises. It leaves the eventual ruling about payment open. -/
namespace Talmud.TheKetubaObjectionToTheVowExplanation
open Catalog

def words : List String := ["אי", "היא", "נתנה", "אצבע", "בין", "שיניה", "כתובה", "מאי", "עבידתה"]

abbrev tension652 (herResponsibility pays : Bool) := herResponsibility && pays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 3 = ["אי", "היא", "נתנה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 6 = ["אי", "היא", "נתנה", "אצבע", "בין", "שיניה"]) ∧
    (tension652 true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 3 = ["כתובה", "מאי", "עבידתה"]) ∧
    (tension652 h true ≠ tension652 false true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheKetubaObjectionToTheVowExplanation

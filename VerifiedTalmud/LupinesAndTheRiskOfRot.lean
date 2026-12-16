import VerifiedTalmud.Catalog
/-! 74b:1. The reply to the question about Ḥizkiya on 74a singles out lupines boiled seven times. For this comparison, the decisive fact is spoilage if left in the shell. A countermodel treats the perishable portion as waste while leaving ordinary selection of food outside this ground of liability. -/
namespace Talmud.LupinesAndTheRiskOfRot
open Catalog

def words : List String := ["דשלקי", "ליה", "שבעא", "זימני", "ואי", "לא", "שקלי", "ליה", "מסרח", "וכפסולת", "מתוך", "אוכל", "דמי:"]

abbrev waste852 (ordinaryWaste spoilsIfLeft : Bool) := ordinaryWaste || spoilsIfLeft

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 4 = ["דשלקי", "ליה", "שבעא", "זימני"]) else
  false

theorem textualCase (spoils : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 9 = ["דשלקי", "ליה", "שבעא", "זימני", "ואי", "לא", "שקלי", "ליה", "מסרח"]) ∧
    (waste852 false spoils = true ↔ spoils = true) := by
  refine ⟨by decide, ?_⟩
  cases spoils <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 9).take 4 = ["וכפסולת", "מתוך", "אוכל", "דמי:"]) ∧
    (waste852 false true = true ∧ ¬ (∀ s, waste852 false s = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, fun h => Bool.noConfusion (h false)⟩

end Talmud.LupinesAndTheRiskOfRot

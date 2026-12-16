import VerifiedTalmud.Catalog
/-! 18b:6. The question addressed to Rabbi Zeira invokes the rule imposing both sets of stringencies. Its applicability remains under discussion. A destination restriction also binds. The practice escapes both sets only when neither place restricts it. -/
namespace Talmud.TravelerAndBothStringencies
open Catalog

def words : List String := ["ור'", "זירא", "לית", "ליה", "נותנין", "עליו", "חומרי", "המקום", "שיצא", "משם", "וחומרי", "המקום", "שהלך", "לשם"]

abbrev bound569 (origin destination : Bool) := origin || destination

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["ור'", "זירא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 4).take 6 = ["נותנין", "עליו", "חומרי", "המקום", "שיצא", "משם"]) ∧
    (bound569 true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 10).take 4 = ["וחומרי", "המקום", "שהלך", "לשם"]) ∧
    (bound569 o d = false ↔ o = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.TravelerAndBothStringencies

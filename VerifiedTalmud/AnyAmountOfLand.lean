import VerifiedTalmud.Catalog
/-! 150a:2. Measure land in any unit. His phrase sets no lower bound beyond having some land. Count the three modes named, money, document and possession. -/
namespace Talmud.AnyAmountOfLand
open Catalog

def words : List String := ["התם", "בדין", "הוא", "דלא", "ליתני", "קרקע", "ואיידי", "דתנא", "רישא", "רבי", "עקיבא", "אומר", "קרקע", "כל", "שהוא", "חייבת", "בפאה", "ובבכורים", "ולכתוב", "עליהם", "פרוזבול", "ולקנות", "עמהם", "נכסים", "שאין", "להם", "אחריות", "בכסף", "ובשטר", "ובחזקה", "משום", "הכי", "קתני", "קרקע"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 3 = ["קרקע", "כל", "שהוא"]) ∧
    (0 < a → a ≤ b → 0 < b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 3 = ["בכסף", "ובשטר", "ובחזקה"]) ∧
    (m = 3 → m - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AnyAmountOfLand

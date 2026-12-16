import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92a:14. Rabbi Yannai’s school includes even the hen of Abimelech’s household. The last flag selects this extended reading. The expansion is in the kinds of creatures included. Membership in the household remains the scope of this interpretation. -/
namespace Talmud.TheExtentOfTheHouseholdVerse
open Catalog

def words : List String := ["(בראשית", "כ,", "יח)", "בעד", "כל", "רחם", "אמרי", "דבי", "ר'", "ינאי", "אפילו", "תרנגולת", "של", "בית", "אבימלך", "לא", "הטילה", "ביצתה"]

abbrev covered333 (household human extended : Bool) := household && (human || extended)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 8).take 2 = ["ר'", "ינאי"]) else
  if p = «abimelech-of-gerar» then decide ((words.drop 14).take 1 = ["אבימלך"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «abimelech-of-gerar» = true ∧
     (words.drop 3).take 7 = ["בעד", "כל", "רחם", "אמרי", "דבי", "ר'", "ינאי"] ∧
     (words.drop 10).take 8 = ["אפילו", "תרנגולת", "של", "בית", "אבימלך", "לא", "הטילה", "ביצתה"]) ∧
    (covered333 true false true = true ∧ covered333 true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «abimelech-of-gerar» = true ∧
     (words.drop 10).take 8 = ["אפילו", "תרנגולת", "של", "בית", "אבימלך", "לא", "הטילה", "ביצתה"]) ∧
    (covered333 h false true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheExtentOfTheHouseholdVerse

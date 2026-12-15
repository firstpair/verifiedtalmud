import VerifiedTalmud.Catalog
/-! 69a:4–5. The first flag marks something attached to the ground, the second something that serves the field. The school of Rabbi Yannai explains the reeds as split canes set under the vines; since they serve the field they are sold with it whether or not they are fixed. The flags are as before. Produce still attached to the ground is sold with the field even when it is due to be cut, so attachment alone includes it whatever its use. -/
namespace Talmud.ReedsAndStandingProduceSoldWithTheField
open Catalog

def paragraph4 : List String := ["ואת", "הקנים", "שבכרם", "שהן", "לצרכו:", "קנים", "מאי", "עבידתייהו", "אמרי", "דבי", "רבי", "ינאי", "קנים", "המחולקין", "שמעמידים", "תחת", "הגפנים", "לר\"מ", "דמשפיין", "אע\"ג", "דלא", "מוקמן", "לרבנן", "הוא", "דמוקמן:"]
def paragraph5 : List String := ["ואת", "התבואה", "המחוברת", "לקרקע", "וכו':", "ואע\"ג", "דמטאי", "למיחצד:", "ואת", "חיצת", "הקנים", "שפחותה", "מבית", "רובע:", "ואע\"ג", "דאלימי:"]

def words : List String := paragraph4 ++ paragraph5
abbrev soldWithField (attached forFieldUse : Bool) : Bool := attached || forFieldUse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 11).take 1 = ["ינאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 12).take 5 = ["קנים", "המחולקין", "שמעמידים", "תחת", "הגפנים"]) ∧
    (soldWithField a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 25).take 3 = ["ואת", "התבואה", "המחוברת"]) ∧
    (soldWithField true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ReedsAndStandingProduceSoldWithTheField

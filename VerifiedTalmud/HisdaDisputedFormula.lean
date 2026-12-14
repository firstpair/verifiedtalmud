import VerifiedTalmud.Catalog
/-! 7b:2. Test reliance on this view alone. The second flag places the expression within the dispute. Rav Ḥisda locates the disagreement here while declining to apply the stricter reading. Compare both possible scopes under that decision. -/
namespace Talmud.HisdaDisputedFormula
open Catalog

def words : List String := ["ופליגא", "דרב", "חסדא", "דההוא", "גברא", "דאמר", "משמתנא", "בנכסיה", "דבריה", "דרב", "ירמיה", "בר", "אבא", "אתא", "לקמיה", "דרב", "חסדא", "א''ל", "לית", "דחש", "לה", "להא", "דרבי", "עקיבא", "קסבר", "במשמתנא", "פליגי"]

abbrev strictReading (adopt disputed : Bool) := adopt && disputed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 10).take 1 = ["ירמיה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 23).take 1 = ["עקיבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 6 = ["לית", "דחש", "לה", "להא", "דרבי", "עקיבא"]) ∧
    (strictReading true d ≠ strictReading false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 3 = ["קסבר", "במשמתנא", "פליגי"]) ∧
    (strictReading false d = strictReading false (!d)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HisdaDisputedFormula

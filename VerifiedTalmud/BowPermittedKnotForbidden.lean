import VerifiedTalmud.Catalog
/-! 105a:10–11. The flags mark an act forbidden only as a rabbinic shevut and one forbidden by Torah law. Only the first was permitted. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai. The flags mark a bow and a knot. A bow cannot lead to liability for a sin offering and is permitted; a knot is not. -/
namespace Talmud.BowPermittedKnotForbidden
open Catalog

def paragraph10 : List String := ["שלא", "התירו", "לך", "אלא", "משום", "שבות:", "היכא", "קאי", "התם", "קאי", "דקאמר", "תנא", "קמא", "קושרה", "ואמר", "ליה", "רבי", "שמעון"]
def paragraph11 : List String := ["עונבה", "עניבה", "דלא", "אתי", "לידי", "חיוב", "חטאת", "שרו", "ליה", "רבנן", "קשירה", "דאתי", "לידי", "חיוב", "חטאת", "לא", "שרו", "ליה", "רבנן:"]

def words : List String := paragraph10 ++ paragraph11
abbrev permittedAct (shevut torahLevel : Bool) : Bool := shevut && !torahLevel
abbrev mayTie (bow knot : Bool) : Bool := bow && !knot

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 3 = ["אלא", "משום", "שבות:"]) ∧
    (permittedAct s t = true ↔ s = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (b k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 9 = ["עניבה", "דלא", "אתי", "לידי", "חיוב", "חטאת", "שרו", "ליה", "רבנן"]) ∧
    (mayTie b k = true ↔ b = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> decide

end Talmud.BowPermittedKnotForbidden

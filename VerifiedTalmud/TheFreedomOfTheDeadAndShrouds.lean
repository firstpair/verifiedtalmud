import VerifiedTalmud.Catalog
/-! 9:3:2. Compare the same putative duty before and after death. The interpretation removes a duty only where one would otherwise apply. Apply the argument only to the deceased wearer in the opening mishna. The duties of a living person handling cloth are outside the test. -/
namespace Talmud.TheFreedomOfTheDeadAndShrouds
open Catalog

def words : List String := ["הלכה:", "תַּכְרִיכֵי", "הַמֵּת", "כו׳.", "כְּתִיב", "בַּמֵּתִים", "חָפְשִׁי", "כֵּיוָן", "שֶׁאָדָם", "מֵת", "נַעֲשֶׂה", "חָפְשִׁי", "מִן", "הַמִּצְוֹת."]

abbrev bound1098 (alive otherwiseBound : Bool) := alive && otherwiseBound
abbrev obstacle1098 (alive otherwiseBound mixed : Bool) := bound1098 alive otherwiseBound && mixed

theorem textualCase (d : Bool) :
    ((words.drop 4).take 10 = ["כְּתִיב", "בַּמֵּתִים", "חָפְשִׁי", "כֵּיוָן", "שֶׁאָדָם", "מֵת", "נַעֲשֶׂה", "חָפְשִׁי", "מִן", "הַמִּצְוֹת."]) ∧
    (bound1098 true d ≠ bound1098 false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d m : Bool) :
    ((words.drop 1).take 3 = ["תַּכְרִיכֵי", "הַמֵּת", "כו׳."] ∧
     (words.drop 7).take 7 = ["כֵּיוָן", "שֶׁאָדָם", "מֵת", "נַעֲשֶׂה", "חָפְשִׁי", "מִן", "הַמִּצְוֹת."]) ∧
    (obstacle1098 false d m = false ∧ obstacle1098 false d m = obstacle1098 false d (!m)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.TheFreedomOfTheDeadAndShrouds

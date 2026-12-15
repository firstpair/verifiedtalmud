import VerifiedTalmud.Catalog
/-! 65a:13–14. The first flag marks the Rabbis’ view (otherwise Rabbi Akiva’s), the second Rabbi Yoḥanan’s reading (otherwise Reish Lakish’s). Reish Lakish assigns bowing to Rabbi Akiva, who needs no significant action; Rabbi Yoḥanan says that even for the Rabbis bending one’s height is an action. ר״ע is Rabbi Akiva. The first flag marks the Rabbis’ view, the second Rabbi Yoḥanan’s reading. If for Reish Lakish bending one’s height is no action for the Rabbis, the lesser striking of the arms is surely none; striking counts at most where bowing does. -/
namespace Talmud.BowingAndTheNecromancersArms
open Catalog

def paragraph13 : List String := ["ואמר", "ר\"ל", "מאן", "תנא", "השתחואה", "ר\"ע", "היא", "דאמר", "לא", "בעינן", "מעשה", "ור'", "יוחנן", "אמר", "אפילו", "תימא", "רבנן", "כפיפת", "קומתו", "לרבנן", "הוי", "מעשה"]
def paragraph14 : List String := ["השתא", "לריש", "לקיש", "כפיפת", "קומתו", "לרבנן", "לא", "הוי", "מעשה", "הקשת", "זרועותיו", "דבעל", "אוב", "הוי", "מעשה"]

def words : List String := paragraph13 ++ paragraph14
abbrev bowingCounts (rabbis yochanan : Bool) : Bool := !rabbis || yochanan
abbrev armsCount (rabbis yochanan : Bool) : Bool := bowingCounts rabbis yochanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 3 = ["השתא", "לריש", "לקיש"]) else
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["ר\"ע", "היא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 3 = ["ור'", "יוחנן", "אמר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 5 = ["כפיפת", "קומתו", "לרבנן", "הוי", "מעשה"]) ∧
    (bowingCounts false y = true ∧ bowingCounts true true = true ∧ bowingCounts true false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 6 = ["הקשת", "זרועותיו", "דבעל", "אוב", "הוי", "מעשה"]) ∧
    (armsCount true false = false ∧ armsCount false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BowingAndTheNecromancersArms

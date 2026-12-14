import VerifiedTalmud.Catalog
/-! 42a:4–5. The first flag is the view, attributed to Rav and Shmuel, that a prohibition on one’s property persists after it leaves his possession; the second marks the Sabbatical Year, when the produce becomes ownerless. Rabbi Yoḥanan’s side is the opposite flag. The second flag marks a vow phrased as “my property”, which by everyone lapses when the property leaves the owner. Only “these properties” could show a prohibition persisting, so that is where a dispute would belong. -/
namespace Talmud.ProhibitionAfterLeavingPossession
open Catalog

def paragraph4 : List String := ["לימא", "בהא", "קמיפלגי", "דרב", "ושמואל", "סברי", "אדם", "אוסר", "דבר", "שברשותו", "אפילו", "לכשיצא", "מרשותו", "ורבי", "יוחנן", "ור\"ל", "סברי", "אין", "אדם", "אוסר", "דבר", "שברשותו", "לכשיצא", "מרשותו"]
def paragraph5 : List String := ["ותיסברא", "מי", "איכא", "למ\"ד", "אין", "אדם", "אוסר", "דבר", "שברשותו", "לכשיצא", "מרשותו", "א\"כ", "ניפלגי", "בנכסים", "אלו", "וכ\"ש", "בנכסי"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayEatLeaning (persistsView sabbatical : Bool) : Bool := sabbatical && !persistsView
abbrev stillForbidden (persistsView saidMine : Bool) : Bool := persistsView && !saidMine

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["דרב", "ושמואל", "סברי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 3 = ["ושמואל", "סברי", "אדם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 10 = ["דרב", "ושמואל", "סברי", "אדם", "אוסר", "דבר", "שברשותו", "אפילו", "לכשיצא", "מרשותו"]) ∧
    (mayEatLeaning true s = false ∧ mayEatLeaning false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 3 = ["ניפלגי", "בנכסים", "אלו"]) ∧
    (stillForbidden v true = false ∧ stillForbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ProhibitionAfterLeavingPossession

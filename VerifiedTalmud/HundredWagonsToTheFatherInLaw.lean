import VerifiedTalmud.Catalog
/-! 146a:6. One hundred wagons of each of the five kinds named (wine, oil, silver, gold, fine wool). Rav Yehuda in the name of Shmuel. -/
namespace Talmud.HundredWagonsToTheFatherInLaw
open Catalog

def words : List String := ["תא", "שמע", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מעשה", "באדם", "אחד", "ששגר", "לבית", "חמיו", "מאה", "קרונות", "של", "כדי", "יין", "ושל", "כדי", "שמן", "ושל", "כלי", "כסף", "ושל", "כלי", "זהב", "ושל", "כלי", "מילת", "ורכב", "בשמחתו", "והלך", "ועמד", "על", "פתח", "בית", "חמיו", "והוציאו", "כוס", "של", "חמין", "ושתה", "ומת"]

abbrev wagons (kinds : Nat) : Nat := 100 * kinds
abbrev teller : Person := «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 5 = ["ששגר", "לבית", "חמיו", "מאה", "קרונות"]) ∧
    (wagons 5 = 500 ∧ wagons 1 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["דאמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    (teller = «shmuel-(amora)» ∧ wagons 2 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HundredWagonsToTheFatherInLaw

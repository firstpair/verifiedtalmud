import VerifiedTalmud.Catalog
/-! 139a:9. Shmuel and Rabbi Yoḥanan hold that it remains in the divine treasury wherever it is. He suggests that rebellion removes the sanctity. The answer makes dedication alone decisive. -/
namespace Talmud.RebelHenTreasury
open Catalog

def words : List String := ["ושמואל", "אמר", "כל", "היכא", "דאיתיה", "בבי", "גזא", "דרחמנא", "איתא", "דכתיב", "(תהלים", "כד,", "א)", "לה'", "הארץ", "ומלואה", "וכן", "אמר", "ר'", "יוחנן", "במקדיש", "תרנגולתו", "לבדק", "הבית", "ומרדה", "אמר", "ליה", "רבי", "שמעון", "בן", "לקיש", "וכיון", "שמרדה", "פקעה", "ליה", "קדושתה", "אמר", "ליה", "בבי", "גזא", "דרחמנא", "איתא", "דכתיב", "לה'", "הארץ", "ומלואה"]

abbrev sacred (dedicated _rebelled : Bool) := dedicated

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 28).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 7 = ["כל", "היכא", "דאיתיה", "בבי", "גזא", "דרחמנא", "איתא"]) ∧
    (sacred d true = sacred d false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 5 = ["וכיון", "שמרדה", "פקעה", "ליה", "קדושתה"]) ∧
    (sacred d r = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.RebelHenTreasury

import VerifiedTalmud.Catalog
/-! 29a:6–7. The flags mark that the newborn is viable and that its head emerged. Shmuel says the head does not exempt for a non-viable one, so both are needed. The flags mark that we follow Rabbi Yoḥanan and that the head emerged. For him the head counts as most of the limbs; Rabbi Elazar says it does not. -/
namespace Talmud.HeadOfANonviableNewborn
open Catalog

def paragraph6 : List String := ["לישנא", "אחרינא", "טעמא", "דיצא", "מחותך", "או", "מסורס", "הא", "כתקנו", "הראש", "פוטר", "תרוייהו", "לית", "להו", "דשמואל", "דאמר", "שמואל", "אין", "הראש", "פוטר", "בנפלים"]
def paragraph7 : List String := ["איכא", "דמתני", "לה", "להא", "שמעתתא", "באפי", "נפשה", "א\"ר", "אלעזר", "אין", "הראש", "כרוב", "אברים", "ורבי", "יוחנן", "אמר", "הראש", "כרוב", "אברים", "וקמיפלגי", "בדשמואל"]

def words : List String := paragraph6 ++ paragraph7
abbrev headExempts (viable headOut : Bool) : Bool := viable && headOut
abbrev headCountsAsMost (yochananView headOut : Bool) : Bool := yochananView && headOut

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["שמואל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (v h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 4 = ["אין", "הראש", "פוטר", "בנפלים"]) ∧
    (headExempts v h = true ↔ v = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases h <;> decide

theorem consequence (y h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 3 = ["הראש", "כרוב", "אברים"]) ∧
    (headCountsAsMost y h = true ↔ y = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases h <;> decide

end Talmud.HeadOfANonviableNewborn

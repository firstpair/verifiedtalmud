import VerifiedTalmud.Catalog
/-! 33b:13–15. Use none for a reported dispute, not an exemption. Exactly one pair reports agreement in either direction. The pairs therefore never give conflicting unanimous rulings for a single direction. Among the four named transmitters, marking the garden-bound direction as disputed identifies one pair and forces agreement on obligation in the opposite direction. -/
namespace Talmud.RavAndRabbahOnTheDirectionOfEntry
open Catalog

def paragraph13 : List String := ["ת\"ר", "בית", "שער", "הפתוח", "לגינה", "ולקיטונית", "רבי", "יוסי", "אומר", "נידון", "כקיטונית", "וחכ\"א", "נידון", "כבית", "שער", "רב", "ושמואל", "דאמרי", "תרוייהו", "מגינה", "לבית", "כולי", "עלמא", "לא", "פליגי", "דחייב", "מאי", "טעמא", "ביאה", "דבית", "היא"]
def paragraph14 : List String := ["כי", "פליגי", "מבית", "לגינה", "מר", "סבר", "קיטונית", "עיקר", "ומר", "סבר", "גינה", "עיקר"]
def paragraph15 : List String := ["רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "מבית", "לגינה", "דכולי", "עלמא", "לא", "פליגי", "דפטור", "מאי", "טעמא", "פיתחא", "דגינה", "הוא", "כי", "פליגי", "מגינה", "לבית", "מר", "סבר", "ביאה", "דבית", "הוא", "ומר", "סבר", "כולה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
def agreement (p : Person) (intoHouse : Bool) : Option Bool := if p = «rav» ∨ p = «shmuel-(amora)» then (if intoHouse then some true else none) else if p = «rabbah-b-nachmani» ∨ p = «rav-yosef-b-chiyya» then (if intoHouse then none else some false) else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["רבי", "יוסי"]) else
  if p = «rav» then decide ((words.drop 15).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["ושמואל"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 43).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 44).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 19).take 7 = ["מגינה", "לבית", "כולי", "עלמא", "לא", "פליגי", "דחייב"] ∧
     (words.drop 48).take 7 = ["מבית", "לגינה", "דכולי", "עלמא", "לא", "פליגי", "דפטור"]) ∧
    ((agreement «rav» d).isSome ≠ (agreement «rabbah-b-nachmani» d).isSome ∧ agreement «rav» d = agreement «shmuel-(amora)» d ∧ agreement «rabbah-b-nachmani» d = agreement «rav-yosef-b-chiyya» d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Person) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 31).take 4 = ["כי", "פליגי", "מבית", "לגינה"] ∧
     (words.drop 60).take 4 = ["כי", "פליגי", "מגינה", "לבית"]) ∧
    (p = «rav» ∨ p = «shmuel-(amora)» ∨ p = «rabbah-b-nachmani» ∨ p = «rav-yosef-b-chiyya» → (agreement p false = none ↔ (p = «rav» ∨ p = «shmuel-(amora)») ∧ agreement p true = some true)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl|rfl|rfl) <;> decide

end Talmud.RavAndRabbahOnTheDirectionOfEntry

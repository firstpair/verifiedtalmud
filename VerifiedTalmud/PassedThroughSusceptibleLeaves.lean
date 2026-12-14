import VerifiedTalmud.Catalog
/-! 25b:8–9. The first flag marks water that passed through an object on its way, the second that the object is susceptible to impurity, as a hand or vegetable leaves are and reed leaves are not. Their gathering must come about through purity; Rabbi Yoḥanan cites Rabbi Yosei bar Abba, who is left unnamed because the catalog has only a Rav Yosei bar Abba. -/
namespace Talmud.PassedThroughSusceptibleLeaves
open Catalog

def paragraph8 : List String := ["תנן", "התם", "נתן", "ידו", "או", "רגלו", "או", "עלי", "ירקות", "כדי", "שיעברו", "מים", "לחבית", "פסולין", "עלי", "קנים", "ועלי", "אגוזים", "כשירה", "זה", "הכלל", "דבר", "המקבל", "טומאה", "פסולין", "דבר", "שאינו", "מקבל", "טומאה", "כשירין"]
def paragraph9 : List String := ["מנא", "הני", "מילי", "דאמר", "רבי", "יוחנן", "משום", "רבי", "יוסי", "בר", "אבא", "אמר", "קרא", "(ויקרא", "יא,", "לו)", "אך", "מעין", "ובור", "מקוה", "מים", "יהיה", "טהור", "הוייתן", "על", "ידי", "טהרה", "תהא"]

def words : List String := paragraph8 ++ paragraph9
abbrev waterFit (passedThrough susceptible : Bool) : Bool := !(passedThrough && susceptible)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 4 = ["דבר", "המקבל", "טומאה", "פסולין"]) ∧
    (waterFit true true = false ∧ waterFit true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 5 = ["הוייתן", "על", "ידי", "טהרה", "תהא"]) ∧
    (waterFit p s = false ↔ (p = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.PassedThroughSusceptibleLeaves

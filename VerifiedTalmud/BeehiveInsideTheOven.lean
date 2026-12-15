import VerifiedTalmud.Catalog
/-! 3a:15–16. The flags mark Rabbi Eliezer’s view and that the perforated hive is stuffed with straw. If a creeping thing is in the oven, the Rabbis hold the food in the hive impure; Rabbi Eliezer holds it pure. The flags mark that the partition saves in the severe case and that the present case is lighter. If it saves from corpse impurity, the severe one, it should save in an earthenware vessel, the light one. Plain Rabbi Eliezer of the Mishnah is Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.BeehiveInsideTheOven
open Catalog

def paragraph15 : List String := ["כוורת", "שהיא", "פחותה", "ופקוקה", "בקש", "ומשולשלת", "לאויר", "התנור", "שרץ", "בתוכה", "התנור", "טמא", "שרץ", "בתנור", "אוכלין", "שבתוכה", "טמאין", "ורבי", "אליעזר", "מטהר"]
def paragraph16 : List String := ["אמר", "רבי", "אליעזר", "קל", "וחומר", "אם", "הציל", "במת", "החמור", "לא", "תציל", "בכלי", "חרס", "הקל"]

def words : List String := paragraph15 ++ paragraph16
abbrev foodPure (eliezerView stuffed : Bool) : Bool := eliezerView && stuffed
abbrev aFortiori (savesInSevere lighter : Bool) : Bool := savesInSevere && lighter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 5 = ["שרץ", "בתנור", "אוכלין", "שבתוכה", "טמאין"]) ∧
    (foodPure false s = false ∧ foodPure true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 9 = ["אם", "הציל", "במת", "החמור", "לא", "תציל", "בכלי", "חרס", "הקל"]) ∧
    (aFortiori true true = true ∧ aFortiori false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BeehiveInsideTheOven

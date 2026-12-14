import VerifiedTalmud.Catalog
/-! 57b:5. The first flag marks a bird; the ruling is stated for birds only. Rabbi Ḥanina kept the salted hen and showed it to his students. -/
namespace Talmud.HenWithTheDislocatedThigh
open Catalog

def words : List String := ["ואמר", "ר'", "יעקב", "בר", "אידי", "אילמלי", "הוה", "רבי", "יוחנן", "באתרא", "דאורו", "בה", "חברוותא", "להתירא", "לא", "פרכיס", "דאמר", "רבי", "חנינא", "אמר", "רבי", "שמוטת", "ירך", "בעוף", "כשרה", "ותרנגולת", "היתה", "לו", "לרבי", "חנינא", "שנשמטה", "ירך", "שלה", "והביאה", "לפני", "רבי", "והתירה", "לו", "ומלחה", "רבי", "חנינא", "והוה", "מורי", "בה", "הלכה", "לתלמידים", "זה", "התיר", "לי", "רבי", "זה", "התיר", "לי", "רבי"]

abbrev kosher (bird dislocatedThigh : Bool) := bird || !dislocatedThigh
def owner : Person := «rabbi-chanina-b-chama»
def permitter : Person := «rabi»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 2).take 3 = ["יעקב", "בר", "אידי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 16).take 3 = ["דאמר", "רבי", "חנינא"]) else
  if p = «rabi» then decide ((words.drop 34).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 4 = ["שמוטת", "ירך", "בעוף", "כשרה"]) ∧
    (kosher b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 33).take 4 = ["והביאה", "לפני", "רבי", "והתירה"]) ∧
    (owner = «rabbi-chanina-b-chama» ∧ permitter = «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HenWithTheDislocatedThigh

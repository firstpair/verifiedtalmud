import VerifiedTalmud.Catalog
/-! 9a:10–11. The flags mark an intact remainder and Rabbi Yoḥanan’s view. Rabbi Yoḥanan says the handful is burned over a lessened remainder; Reish Lakish says it is not. With an intact remainder both agree. The flags mark Rabbi Eliezer’s measure and that the remainder was lost or burned. By Rabbi Eliezer’s measure the offering is valid; by Rabbi Yehoshua’s it is invalid once the remainder is lost. -/
namespace Talmud.HandfulOverALessenedRemainder
open Catalog

def paragraph10 : List String := ["איתמר", "שירים", "שחסרו", "בין", "קמיצה", "להקטרה", "רבי", "יוחנן", "אמר", "מקטיר", "קומץ", "עליהן", "וריש", "לקיש", "אמר", "אין", "מקטיר", "קומץ", "עליהן", "אליבא", "דר'", "אליעזר", "כ\"ע", "לא", "פלוגי", "כי", "פליגי", "אליבא", "דר'", "יהושע"]
def paragraph11 : List String := ["דתנן", "נטמאו", "שיריה", "נשרפו", "שיריה", "אבדו", "שיריה", "כמדת", "ר'", "אליעזר", "כשרה", "כמדת", "רבי", "יהושע", "פסולה"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayBurnHandful (remainderIntact rYohanansView : Bool) : Bool := remainderIntact || rYohanansView
abbrev validOffering (rEliezersMeasure remainderLost : Bool) : Bool := rEliezersMeasure || !remainderLost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["רבי", "יוחנן", "אמר", "מקטיר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 3 = ["וריש", "לקיש", "אמר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 38).take 3 = ["ר'", "אליעזר", "כשרה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 41).take 4 = ["כמדת", "רבי", "יהושע", "פסולה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 13 = ["רבי", "יוחנן", "אמר", "מקטיר", "קומץ", "עליהן", "וריש", "לקיש", "אמר", "אין", "מקטיר", "קומץ", "עליהן"]) ∧
    (mayBurnHandful false true = true ∧ mayBurnHandful false false = false ∧ mayBurnHandful true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 37).take 8 = ["כמדת", "ר'", "אליעזר", "כשרה", "כמדת", "רבי", "יהושע", "פסולה"]) ∧
    (validOffering true l = true ∧ validOffering false true = false ∧ validOffering false false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HandfulOverALessenedRemainder

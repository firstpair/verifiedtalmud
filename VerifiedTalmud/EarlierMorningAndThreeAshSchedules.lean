import VerifiedTalmud.Catalog
/-! 20b:2–3. Rank first watch, midnight and ordinary cockcrow window in increasing time order. Use separate festival and nonfestival cases with the fast flag selecting between nonfestival schedules. -/
namespace Talmud.EarlierMorningAndThreeAshSchedules
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "ר'", "יוחנן", "ממשמע", "שנא'", "כל", "הלילה", "איני", "יודע", "שהוא", "עד", "הבקר", "ומה", "ת\"ל", "עד", "הבקר", "תן", "בקר", "לבקרו", "של", "לילה"]
def paragraph3 : List String := ["הלכך", "בכל", "יום", "תורמין", "את", "המזבח", "בקריאת", "הגבר", "או", "סמוך", "לו", "בין", "מלפניו", "בין", "מלאחריו", "סגיא", "ביוה\"כ", "דאיכא", "חולשא", "דכ\"ג", "עבדינן", "מחצות", "וברגלים", "דנפישי", "ישראל", "ונפישי", "קרבנות", "עבדינן", "מאשמורת", "הראשונה", "כדקתני", "טעמא", "לא", "היתה", "קריאת", "הגבר", "מגעת", "עד", "שהית'", "עזרה", "מלאה", "מישראל"]

def words : List String := paragraph2 ++ paragraph3
abbrev schedule (festival fast : Bool) := if festival then 0 else if fast then 1 else 2
abbrev interpreter := «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אלא", "אמר", "ר'", "יוחנן"] ∧
     (words.drop 17).take 5 = ["תן", "בקר", "לבקרו", "של", "לילה"] ∧
     (words.drop 23).take 7 = ["בכל", "יום", "תורמין", "את", "המזבח", "בקריאת", "הגבר"] ∧
     (words.drop 42).take 2 = ["עבדינן", "מחצות"]) ∧
    (interpreter = «rabbi-yochanan-b-napacha» ∧ schedule false true < schedule false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 44).take 8 = ["וברגלים", "דנפישי", "ישראל", "ונפישי", "קרבנות", "עבדינן", "מאשמורת", "הראשונה"]) ∧
    (schedule true false < schedule false f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EarlierMorningAndThreeAshSchedules

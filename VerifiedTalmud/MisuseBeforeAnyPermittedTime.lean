import VerifiedTalmud.Catalog
/-! 102a:7–9. The first flag says the offering once had a time when it was permitted to the priests, the second that it is consecrated. Misuse applies only to one that never had such a time. Rabbi Yehoshua of the mishna is taken to be Rabbi Yehoshua ben Ḥananya. The first flag says the offering was disqualified at slaughter, by intent beyond its time or place or by unfit priests, the second that its blood was validly sprinkled. Only a valid sprinkling without such a flaw gives a permitted time; otherwise one is liable for misuse. -/
namespace Talmud.MisuseBeforeAnyPermittedTime
open Catalog

def paragraph7 : List String := ["מיתיבי", "כלל", "אמר", "רבי", "יהושע", "כל", "שהיתה", "לו", "שעת", "היתר", "לכהנים", "אין", "מועלין", "בה", "וכל", "שלא", "היתה", "לו", "שעת", "היתר", "לכהנים", "מועלין", "בה"]
def paragraph8 : List String := ["ואיזהו", "שעת", "היתר", "לכהנים", "שלנה", "ושנטמאת", "ושיצאה"]
def paragraph9 : List String := ["ואיזו", "היא", "שלא", "היתה", "לו", "שעת", "היתר", "לכהנים", "שנשחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "ושקבלו", "פסולין", "וזרקו", "את", "דמה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev misuseLiable (hadPermittedTime consecrated : Bool) := consecrated && !hadPermittedTime
abbrev permittedTime (flawAtSlaughter sprinkledValidly : Bool) := sprinkledValidly && !flawAtSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 4 = ["כלל", "אמר", "רבי", "יהושע"]) else
  false

theorem textualCase (h c : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 9 = ["כל", "שהיתה", "לו", "שעת", "היתר", "לכהנים", "אין", "מועלין", "בה"]) ∧
    (misuseLiable h c = true ↔ c = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

theorem consequence (f s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 38).take 5 = ["שנשחטה", "חוץ", "לזמנה", "וחוץ", "למקומה"]) ∧
    (misuseLiable (permittedTime f s) true = true ↔ f = true ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.MisuseBeforeAnyPermittedTime

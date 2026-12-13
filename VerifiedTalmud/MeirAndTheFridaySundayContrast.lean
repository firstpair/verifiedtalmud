import VerifiedTalmud.Catalog
/-! 137a:11–12. Within Meir’s report the two positions agree on the overdue case. They separate only if the mistaken substitution anticipates a later obligation. Only one of the reported opinions changes the outcome when the case changes from overdue to premature. -/
namespace Talmud.MeirAndTheFridaySundayContrast
open Catalog

def paragraph11 : List String := ["רב", "יהודה", "מתני", "פטור", "דתניא", "א\"ר", "מאיר", "לא", "נחלקו", "ר\"א", "ורבי", "יהושע", "על", "מי", "שהיו", "לו", "ב'", "תינוקות", "אחד", "למול", "בע\"ש", "ואחד", "למול", "בשבת", "ושכח", "ומל", "את", "של", "ע\"ש", "בשבת", "שהוא", "פטור"]
def paragraph12 : List String := ["על", "מה", "נחלקו", "על", "מי", "שהיו", "לו", "ב'", "תינוקות", "אחד", "למול", "אחר", "השבת", "וא'", "למול", "בשבת", "ושכח", "ומל", "את", "של", "אחר", "השבת", "בשבת", "שר\"א", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר"]

def words : List String := paragraph11 ++ paragraph12
def liable (eliezer later : Bool) := eliezer && later

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 1 = ["מאיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 55).take 1 = ["שר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 7).take 2 = ["לא", "נחלקו"] ∧
     (words.drop 27).take 5 = ["של", "ע\"ש", "בשבת", "שהוא", "פטור"] ∧
     (words.drop 51).take 4 = ["של", "אחר", "השבת", "בשבת"] ∧
     (words.drop 55).take 6 = ["שר\"א", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר"]) ∧
    (liable true l ≠ liable false l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 32).take 3 = ["על", "מה", "נחלקו"] ∧
     (words.drop 41).take 4 = ["אחד", "למול", "אחר", "השבת"] ∧
     (words.drop 58).take 3 = ["ורבי", "יהושע", "פוטר"]) ∧
    (liable e false ≠ liable e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MeirAndTheFridaySundayContrast

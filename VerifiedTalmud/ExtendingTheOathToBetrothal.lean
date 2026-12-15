import VerifiedTalmud.Catalog
/-! 27b:5–11. Under Ulla’s derivation, start with an independently required marriage oath. The earlier period enters only through extension. This tests the source case of the school’s proposed inference. Its monetary application is raised here. -/
namespace Talmud.ExtendingTheOathToBetrothal
open Catalog

def paragraph5 : List String := ["וזוקקים", "את", "הנכסים", "וכו':", "אמר", "עולא", "מנין", "לגלגול", "שבועה", "מן", "התורה"]
def paragraph6 : List String := ["שנאמר", "(במדבר", "ה,", "כב)", "ואמרה", "האשה", "אמן", "אמן", "ותנן", "על", "מה", "היא", "אומרת", "אמן", "אמן", "אמן", "על", "האלה", "אמן", "על", "השבועה", "אמן", "אם", "מאיש", "זה", "אמן", "אם", "מאיש", "אחר", "אמן", "שלא", "סטיתי", "ארוסה", "ונשואה", "ושומרת", "יבם", "וכנוסה"]
def paragraph7 : List String := ["האי", "ארוסה", "היכי", "דמי", "אילימא", "דקני", "לה", "כשהיא", "ארוסה", "וקא", "משקי", "לה", "כשהיא", "ארוסה", "והתנן", "ארוסה", "ושומרת", "יבם", "לא", "שותות", "ולא", "נוטלות", "כתובה", "מ\"ט", "(במדבר", "ה,", "יט)", "תחת", "אישך", "אמר", "רחמנא", "וליכא"]
def paragraph8 : List String := ["אלא", "דקני", "לה", "כשהיא", "ארוסה", "ונסתרה", "כשהיא", "ארוסה", "וקא", "משקי", "לה", "כשהיא", "נשואה"]
def paragraph9 : List String := ["מי", "בדקי", "לה", "מיא", "(במדבר", "ה,", "לא)", "ונקה", "האיש", "מעון", "אמר", "רחמנא", "בזמן", "שהאיש", "מנוקה", "מעון", "מים", "בודקים", "את", "אשתו", "אין", "איש", "מנוקה", "מעון", "אין", "המים", "בודקים", "את", "אשתו"]
def paragraph10 : List String := ["אלא", "ע\"י", "גלגול"]
def paragraph11 : List String := ["אשכחן", "סוטה", "דאיסורא", "ממונא", "מנלן", "תנא", "דבי", "רבי", "ישמעאל", "ק\"ו", "ומה", "סוטה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev coveredPeriods (marriageOath extend : Bool) := (marriageOath,marriageOath && extend)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 5).take 1 = ["עולא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 132).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 7 = ["אמר", "עולא", "מנין", "לגלגול", "שבועה", "מן", "התורה"] ∧
     (words.drop 40).take 5 = ["אמן", "שלא", "סטיתי", "ארוסה", "ונשואה"] ∧
     (words.drop 63).take 5 = ["ארוסה", "ושומרת", "יבם", "לא", "שותות"] ∧
     (words.drop 122).take 3 = ["אלא", "ע\"י", "גלגול"]) ∧
    ((coveredPeriods m e).2 = true ↔ m = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (m e : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 122).take 3 = ["אלא", "ע\"י", "גלגול"] ∧
     (words.drop 125).take 9 = ["אשכחן", "סוטה", "דאיסורא", "ממונא", "מנלן", "תנא", "דבי", "רבי", "ישמעאל"]) ∧
    (coveredPeriods m e ≠ (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.ExtendingTheOathToBetrothal

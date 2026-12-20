import VerifiedTalmud.Catalog
/-! 59a:4. The exiting animal may already be singled out by its position. If so, the observation is compatible both with automatic sanctity and with needing identification. In this comparison pointing can play the role of identification even without words. The later case leaves the animal inside. Only excluding both rival explanations isolates Rava’s proposed automatic rule. -/
namespace Talmud.TheTenthLeftInside
open Catalog

def words : List String := ["ודלמא", "שאני", "התם", "דאיברר", "ליה", "עשירי", "אי", "נמי", "דאחוי", "עילויה"]
def context59ap2 : List String := ["אמר", "רבא", "עשירי", "מאליו", "הוא", "קדוש", "מנא", "ליה", "לרבא", "הא", "אילימא", "מהא", "דתניא", "אין", "לי", "אלא", "שקרא", "שמו", "עשירי", "לא", "קרא", "שמו", "עשירי", "מנין", "ת\"ל", "עשירי", "יהיה", "קדש", "מ\"מ"]
def context59ap3 : List String := ["ודלמא", "עשירי", "הוא", "דלא", "קרייה", "קדש", "קרייה", "אלא", "מהא", "דתניא", "קרא", "לתשיעי", "עשירי", "ויצא", "העשירי", "ולא", "דבר", "התשיעי", "נאכל", "במומו", "והעשירי", "מעשר"]
def context59ap7 : List String := ["אלא", "מהא", "דתניא", "קרא", "לתשיעי", "עשירי", "ונשתייר", "עשירי", "בדיר", "התשיעי", "נאכל", "במומו", "והעשירי", "מעשר", "והתניא", "תשיעי", "חולין"]


def explained (automatic identified pointed : Bool) := automatic || identified || pointed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context59ap2.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem silence (pointed : Bool) :
    (inPassage «rava» = true ∧
     (context59ap3.drop 13).take 4 = ["ויצא", "העשירי", "ולא", "דבר"] ∧
     (words.drop 0).take 6 = ["ודלמא", "שאני", "התם", "דאיברר", "ליה", "עשירי"]) ∧
    (explained true true pointed = explained false true pointed ∧ explained false true pointed = true) := by
  refine ⟨by decide, ?_⟩
  cases pointed <;> decide

theorem gesture (identified pointed : Bool) :
    (inPassage «rava» = true ∧
     (context59ap7.drop 6).take 3 = ["ונשתייר", "עשירי", "בדיר"] ∧
     (words.drop 6).take 4 = ["אי", "נמי", "דאחוי", "עילויה"]) ∧
    (explained true identified pointed ≠ explained false identified pointed ↔ identified = false ∧ pointed = false) := by
  refine ⟨by decide, ?_⟩
  cases identified <;> cases pointed <;> decide

end Talmud.TheTenthLeftInside

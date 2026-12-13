import VerifiedTalmud.Catalog
/-! 49b:6. The text associates one method with each diner but does not specify which is which. For either proposed assignment to Rabbi Yose there exists a compatible assignment for the pair. Even without assigning either criticism to a named speaker, agreement between two reconstructions on one diner forces agreement on the other. -/
namespace Talmud.YoseAndYehudaAtThePorridgeBowl
open Catalog

def words : List String := ["רבי", "יוסי", "ורבי", "יהודה", "חד", "אכיל", "דייסא", "באצבעתיה", "וחד", "אכיל", "בהוצא", "א\"ל", "דאכיל", "בהוצא", "לדאכיל", "באצבעתיה", "עד", "מתי", "אתה", "מאכילני", "צואתך", "אמר", "ליה", "דאכיל", "באצבעתיה", "לדאכיל", "בהוצא", "עד", "מתי", "אתה", "מאכילני", "רוקך"]

def supported (finger : Person → Bool) := finger «rabbi-yose-b-chalafta» ≠ finger «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 7 = ["חד", "אכיל", "דייסא", "באצבעתיה", "וחד", "אכיל", "בהוצא"]) ∧
    (∀ b, ∃ f, supported f ∧ f «rabbi-yose-b-chalafta» = b) := by
  refine ⟨by decide, ?_⟩
  intro b
  refine ⟨fun p => if p = «rabbi-yose-b-chalafta» then b else !b,?_⟩
  cases b <;> unfold supported <;> decide

theorem consequence (f g : Person → Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 4 = ["דאכיל", "בהוצא", "לדאכיל", "באצבעתיה"] ∧
     (words.drop 23).take 4 = ["דאכיל", "באצבעתיה", "לדאכיל", "בהוצא"]) ∧
    (supported f → supported g → (f «rabbi-yose-b-chalafta» = g «rabbi-yose-b-chalafta» ↔ f «rabbi-yehudah-b-ilai» = g «rabbi-yehudah-b-ilai»)) := by
  refine ⟨by decide, ?_⟩
  unfold supported
  cases f «rabbi-yose-b-chalafta» <;> cases g «rabbi-yose-b-chalafta» <;> cases f «rabbi-yehudah-b-ilai» <;> cases g «rabbi-yehudah-b-ilai» <;> decide

end Talmud.YoseAndYehudaAtThePorridgeBowl

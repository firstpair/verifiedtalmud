import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 76a:20–21. Forty loaves are the proper way to perform the commandment; four still discharge the obligation. The answer is that the portions were separated while it was still dough. -/
namespace Talmud.FourLoavesForForty
open Catalog

def paragraph20 : List String := ["אמר", "רב", "טובי", "בר", "קיסנא", "אמר", "שמואל", "לחמי", "תודה", "שאפאן", "ארבע", "חלות", "יצא", "והא", "בעינן", "ארבעים", "למצוה"]
def paragraph21 : List String := ["והא", "בעי", "אפרושי", "תרומה", "מינייהו", "וכי", "תימא", "דמפריש", "מכל", "חדא", "וחדא", "אחד", "אמר", "רחמנא", "שלא", "יטול", "פרוס", "דאפרשינהו", "בלישה"]

def words : List String := paragraph20 ++ paragraph21
abbrev wholeLoafGiven (separatedInDough : Bool) := separatedInDough

def inPassage (p : Person) : Bool :=
  if p = «rav-tovi-b-kisna» then decide ((words.drop 2).take 3 = ["טובי", "בר", "קיסנא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase (usual baked : Nat) :
    (inPassage «rav-tovi-b-kisna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["שאפאן", "ארבע", "חלות", "יצא"] ∧
     (words.drop 13).take 4 = ["והא", "בעינן", "ארבעים", "למצוה"]) ∧
    (usual = 40 → baked = 4 → baked < usual ∧ usual = 10 * baked) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rav-tovi-b-kisna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 6 = ["אחד", "אמר", "רחמנא", "שלא", "יטול", "פרוס"]) ∧
    (wholeLoafGiven d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FourLoavesForForty

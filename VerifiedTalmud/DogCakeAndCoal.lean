import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23a:8–10. The Mishnah’s full payment for the cake falls on the dog’s owner. Rav Mari son of Rav Kahana infers that ordinary doors count as dug through for a dog, so digging is its usual way. Paragraph 10 adds that the cake was eaten on the stack of its own owner. -/
namespace Talmud.DogCakeAndCoal
open Catalog

def paragraph8 : List String := ["על", "החררה", "משלם", "כו':", "מאן", "חייב", "בעל", "כלב", "וליחייב", "נמי", "בעל", "גחלת", "בששימר", "גחלתו"]
def paragraph9 : List String := ["אי", "כששימר", "גחלתו", "מאי", "בעי", "כלב", "התם", "בשחתר", "אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "זאת", "אומרת", "סתם", "דלתות", "חתורות", "הן", "אצל", "כלב"]
def paragraph10 : List String := ["דאכלה", "היכא", "אילימא", "דאכלה", "בגדיש", "דעלמא", "הא", "בעינן", "(שמות", "כב,", "ד)", "וביער", "בשדה", "אחר", "וליכא", "לא", "צריכא", "דאכלה", "בגדיש", "דבעל", "חררה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev coalOwnerLiable (guardedCoal dogEntered : Bool) := !guardedCoal && dogEntered
abbrev dogOwnerLiable (diggingIsUsual dugIn : Bool) := !dugIn || diggingIsUsual

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 23).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 4).take 4 = ["מאן", "חייב", "בעל", "כלב"] ∧
     (words.drop 12).take 2 = ["בששימר", "גחלתו"]) ∧
    (coalOwnerLiable true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 30).take 6 = ["סתם", "דלתות", "חתורות", "הן", "אצל", "כלב"] ∧
     (words.drop 53).take 4 = ["דאכלה", "בגדיש", "דבעל", "חררה"]) ∧
    (dogOwnerLiable n true = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DogCakeAndCoal

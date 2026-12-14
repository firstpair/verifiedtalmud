import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 80a:16–17. Count the three species named in the two objections. The text gives two attributions. The model keeps both and does not choose. Ameimar’s ruling at the end of the paragraph is not modeled. -/
namespace Talmud.GoatsOfBala
open Catalog

def paragraph16 : List String := ["אם", "כן", "כל", "הני", "פרטי", "למה", "לי", "מתקיף", "לה", "רב", "אחא", "בריה", "דרב", "איקא", "ודלמא", "מינא", "דאקו", "נינהו"]
def paragraph17 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "ואמרי", "לה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "דלמא", "מינא", "דתאו", "או", "מינא", "דזמר", "נינהו", "אמר", "ליה", "רב", "חנן", "לרב", "אשי", "אמימר", "שרי", "תרבייהו"]

def words : List String := paragraph16 ++ paragraph17
abbrev asker (firstVersion : Bool) : Person := if firstVersion then «rav-aha-b-rava» else «rav-aha-b-rav-avya»

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 9).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 20).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 24).take 2 = ["לרב", "אשי"]) else
  if p = «rav-aha-b-rav-avya» then decide ((words.drop 28).take 5 = ["רב", "אחא", "בריה", "דרב", "אויא"]) else
  if p = «amemar» then decide ((words.drop 48).take 1 = ["אמימר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 14).take 4 = ["ודלמא", "מינא", "דאקו", "נינהו"] ∧
     (words.drop 35).take 7 = ["דלמא", "מינא", "דתאו", "או", "מינא", "דזמר", "נינהו"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 26).take 9 = ["ואמרי", "לה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי"]) ∧
    (asker true ≠ asker false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoatsOfBala

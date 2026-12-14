import VerifiedTalmud.Catalog
/-! 23a:15–17. The flags mark a carcass in the minority and a majority that can become like the minority. Slaughtered meat cannot become a carcass; a carcass loses its impurity when it rots. Whatever can become like the other is not nullified, whichever kind is in the minority. -/
namespace Talmud.CarcassNullifiedInSlaughtered
open Catalog

def paragraph15 : List String := ["גמ׳", "אמר", "רב", "חסדא", "נבילה", "בטילה", "בשחוטה", "שאי", "אפשר", "לשחוטה", "שתעשה", "נבילה"]
def paragraph16 : List String := ["ושחוטה", "אינה", "בטילה", "בנבילה", "שאפשר", "לנבילה", "שתעשה", "שחוטה", "דלכי", "מסרחה", "פרחה", "טומאתה"]
def paragraph17 : List String := ["ורבי", "חנינא", "אמר", "כל", "שאפשר", "לו", "להיות", "כמוהו", "אינו", "בטל", "וכל", "שאי", "אפשר", "לו", "להיות", "כמוהו", "בטל"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev nullified (minorityIsCarcass majorityCanBecomeLikeIt : Bool) := !majorityCanBecomeLikeIt

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 24).take 3 = ["ורבי", "חנינא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 8 = ["נבילה", "בטילה", "בשחוטה", "שאי", "אפשר", "לשחוטה", "שתעשה", "נבילה"]) ∧
    (nullified true false = true ∧ nullified false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 27).take 7 = ["כל", "שאפשר", "לו", "להיות", "כמוהו", "אינו", "בטל"]) ∧
    (nullified m c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.CarcassNullifiedInSlaughtered

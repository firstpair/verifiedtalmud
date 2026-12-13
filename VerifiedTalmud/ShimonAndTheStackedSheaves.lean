import VerifiedTalmud.Catalog
/-! 45a:20–21. Hold prior handling of the upper sheaf fixed. Changing whether concealment disqualifies a sheaf changes the answer for the lower sheaf alone. Within this pair, varying the effect of prior handling changes only the upper sheaf’s classification. The contrast about the lower sheaf requires another condition. -/
namespace Talmud.ShimonAndTheStackedSheaves
open Catalog

def paragraph20 : List String := ["תא", "שמע", "עומר", "שהחזיק", "בו", "להוליכו", "לעיר", "והניחו", "על", "גבי", "חבירו", "ושכחו", "התחתון", "שכחה", "והעליון", "אינו", "שכחה", "רבי", "שמעון", "בן", "יהודה", "אומר", "משום", "רבי", "שמעון", "שניהם", "אינן", "שכחה", "התחתון", "מפני", "שהוא", "טמון", "והעליון", "מפני", "שהוא", "צף", "עד", "כאן", "לא", "פליגי", "אלא", "בתחתון", "אבל", "בעליון", "דברי", "הכל", "לא", "הואי", "שכחה"]
def paragraph21 : List String := ["שאני", "התם", "כיון", "דאחזיק", "ביה", "זכה", "ביה", "אי", "הכי", "מאי", "איריא", "על", "גבי", "חבירו", "אפילו", "בשדה", "נמי", "אין", "הכי", "נמי", "והאי", "דקתני", "על", "גבי", "חבירו", "משום", "תחתון"]

def words : List String := paragraph20 ++ paragraph21
def forgotten (upper previouslyHeld excludeHidden : Bool) := !(upper && previouslyHeld) && !(!upper && excludeHidden)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 17).take 4 = ["רבי", "שמעון", "בן", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 3 = ["משום", "רבי", "שמעון"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["התחתון", "שכחה", "והעליון", "אינו", "שכחה"] ∧
     (words.drop 28).take 8 = ["התחתון", "מפני", "שהוא", "טמון", "והעליון", "מפני", "שהוא", "צף"]) ∧
    (forgotten u true true ≠ forgotten u true false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u h : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 51).take 5 = ["כיון", "דאחזיק", "ביה", "זכה", "ביה"] ∧
     (words.drop 69).take 7 = ["והאי", "דקתני", "על", "גבי", "חבירו", "משום", "תחתון"]) ∧
    (forgotten u true h ≠ forgotten u false h ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases h <;> decide

end Talmud.ShimonAndTheStackedSheaves

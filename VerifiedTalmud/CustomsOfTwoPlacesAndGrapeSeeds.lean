import VerifiedTalmud.Catalog
/-! 110a:7–8. The man comes from the place of Rav Yehuda, where the practice is lenient, to a strict place; his answer is that he ate outside the town boundary. He is named only earlier on the page. The answer given is that the seeds were more than twelve months old. -/
namespace Talmud.CustomsOfTwoPlacesAndGrapeSeeds
open Catalog

def paragraph7 : List String := ["אייתוה", "לקמיה", "דרב", "חסדא", "אמר", "ליה", "אמאי", "תעביד", "הכי", "אמר", "ליה", "מאתרא", "דרב", "יהודה", "אנא", "דאכיל", "אמר", "ליה", "ולית", "לך", "נותנין", "עליו", "חומרי", "המקום", "שיצא", "משם", "וחומרי", "המקום", "שהלך", "לשם", "אמר", "ליה", "חוץ", "לתחום", "אכלתינהו"]
def paragraph8 : List String := ["ובמה", "טויתינהו", "אמר", "ליה", "בפורצני", "ודלמא", "מיין", "נסך", "הויא", "אמר", "ליה", "לאחר", "שנים", "עשר", "חדש", "הוו"]

def words : List String := paragraph7 ++ paragraph8
abbrev bound (leftStrict arrivedStrict insideBoundary : Bool) := (leftStrict || arrivedStrict) && insideBoundary
abbrev seedsPermitted (months : Nat) := decide (months ≥ 12)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["דרב", "חסדא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 10 = ["נותנין", "עליו", "חומרי", "המקום", "שיצא", "משם", "וחומרי", "המקום", "שהלך", "לשם"] ∧
     (words.drop 32).take 3 = ["חוץ", "לתחום", "אכלתינהו"]) ∧
    (bound false true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 46).take 5 = ["לאחר", "שנים", "עשר", "חדש", "הוו"]) ∧
    (seedsPermitted 12 = true ∧ seedsPermitted 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CustomsOfTwoPlacesAndGrapeSeeds

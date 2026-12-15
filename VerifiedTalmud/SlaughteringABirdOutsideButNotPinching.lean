import VerifiedTalmud.Catalog
/-! 107a:15–16. Yes: “or that slaughters” adds the bird to the animal. He is exempt: “this is the matter” limits liability to slaughter, though pinching is the way a bird offering is made fit inside. -/
namespace Talmud.SlaughteringABirdOutsideButNotPinching
open Catalog

def paragraph15 : List String := ["דתניא", "אשר", "ישחט", "אין", "לי", "אלא", "שוחט", "בהמה", "שחט", "עוף", "מנ\"ל", "ת\"ל", "או", "אשר", "ישחט"]
def paragraph16 : List String := ["יכול", "אף", "המולק", "ודין", "הוא", "מה", "שחיטה", "דאין", "דרך", "הכשירה", "בפנים", "חייב", "מליקה", "שדרך", "הכשירה", "בפנים", "אינו", "דין", "שהוא", "חייב", "ת\"ל", "(ויקרא", "יז,", "ב)", "זה", "הדבר"]

def words : List String := paragraph15 ++ paragraph16
abbrev liableOutside (act : String) (outside : Bool) : Bool := outside && (act = "slaughter animal" || act = "slaughter bird")

theorem textualCase  :
    ((words.drop 12).take 3 = ["או", "אשר", "ישחט"]) ∧
    (liableOutside "slaughter bird" true = true ∧ liableOutside "slaughter animal" true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 2 = ["זה", "הדבר"]) ∧
    (liableOutside "pinching" true = false ∧ liableOutside "slaughter bird" false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteringABirdOutsideButNotPinching

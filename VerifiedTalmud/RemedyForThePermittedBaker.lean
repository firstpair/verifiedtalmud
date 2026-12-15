import VerifiedTalmud.Catalog
/-! 17b:1–2. Rav Adda bar Mattana (Hebrew מתנה, catalog spelling מתנא) answers that the tanna teaches a remedy for the permitted case, not for one who transgressed. The first flag is the permitted case, the second the transgression. The first flag says he placed an eiruv, the second that he ate it before baking or insulating. If it was eaten first, he may not bake, cook or insulate, for himself or for others. -/
namespace Talmud.RemedyForThePermittedBaker
open Catalog

def paragraph1 : List String := ["ואי", "איתא", "ליתני", "עבר", "ואפה", "מותר", "אמר", "רב", "אדא", "בר", "מתנה", "תנא", "תקנתא", "דהיתרא", "קתני", "תקנתא", "דאסורא", "לא", "קתני"]
def paragraph2 : List String := ["ת\"ש", "מי", "שהניח", "עירובי", "תבשילין", "הרי", "זה", "אופה", "ומבשל", "ומטמין", "ואם", "רצה", "לאכול", "את", "עירובו", "הרשות", "בידו", "אכלו", "עד", "שלא", "אפה", "עד", "שלא", "הטמין", "הרי", "זה", "לא", "יאפה", "ולא", "יבשל", "ולא", "יטמין", "לא", "לו", "ולא", "לאחרים", "ולא", "אחרים", "אופין", "ומבשלין", "לו"]

def words : List String := paragraph1 ++ paragraph2
abbrev taughtRemedy (permittedCase transgressed : Bool) : Bool := permittedCase && !transgressed
abbrev mayBake (placedEiruv ateItBeforeBaking : Bool) : Bool := placedEiruv && !ateItBeforeBaking

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 8).take 3 = ["אדא", "בר", "מתנה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 11).take 8 = ["תנא", "תקנתא", "דהיתרא", "קתני", "תקנתא", "דאסורא", "לא", "קתני"]) ∧
    (taughtRemedy true false = true ∧ taughtRemedy p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 36).take 11 = ["אכלו", "עד", "שלא", "אפה", "עד", "שלא", "הטמין", "הרי", "זה", "לא", "יאפה"]) ∧
    (mayBake true false = true ∧ mayBake e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RemedyForThePermittedBaker

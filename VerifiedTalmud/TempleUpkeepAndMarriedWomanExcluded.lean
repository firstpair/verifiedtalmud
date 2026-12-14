import VerifiedTalmud.Catalog
/-! 2b:22–25. Like peace offerings, anything consecrated to the altar makes one liable for eating it while impure; items consecrated for the Temple upkeep are excluded. Like a sister, who has no permission in the lifetime of the one who forbids her, so every such relative; a married woman, permitted once her husband dies, is excluded. Rav Bivi is taken as Rav Bivi bar Abaye, named at the start of the passage. -/
namespace Talmud.TempleUpkeepAndMarriedWomanExcluded
open Catalog

def paragraph22 : List String := ["כיצד", "(ויקרא", "ז,", "כ)", "והנפש", "אשר", "תאכל", "בשר", "וגו'", "והלא", "שלמים", "בכלל", "הקדשים", "היו", "למה", "יצאו"]
def paragraph23 : List String := ["להקיש", "אליהן", "מה", "שלמים", "שהן", "קדשי", "מזבח", "וחייבין", "עליהן", "אף", "כל", "שהן", "קדשי", "מזבח", "חייבין", "עליהן", "יצאו", "קדשי", "בדק", "הבית"]
def paragraph24 : List String := ["אמר", "ליה", "רב", "ביבי", "בר", "מינה", "לאו", "מי", "אמרת", "התם", "יצאו", "קדשי", "בדק", "הבית"]
def paragraph25 : List String := ["הכא", "נמי", "מה", "אחותו", "מיוחדת", "שהיא", "ערוה", "ואין", "לה", "היתר", "בחיי", "אוסרה", "אף", "כל", "שאין", "לה", "היתר", "בחיי", "אוסרה", "יצאה", "אשת", "איש", "שיש", "לה", "היתר", "בחיי", "בעלה"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25
abbrev liableImpure (altarOffering templeUpkeep : Bool) := altarOffering && !templeUpkeep
abbrev karetForSister (incestuous permittedInLife : Bool) := incestuous && !permittedInLife

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 36).take 4 = ["אמר", "ליה", "רב", "ביבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 16).take 9 = ["להקיש", "אליהן", "מה", "שלמים", "שהן", "קדשי", "מזבח", "וחייבין", "עליהן"]) ∧
    (liableImpure a true = false ∧ liableImpure true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 69).take 7 = ["יצאה", "אשת", "איש", "שיש", "לה", "היתר", "בחיי"]) ∧
    (karetForSister i true = false ∧ karetForSister true false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TempleUpkeepAndMarriedWomanExcluded

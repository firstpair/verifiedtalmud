import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 107b:9–10. Season 1 is summer, against the heat; season 2 is winter, against the cold. Those who do not hunger are not struck by heat or sun. The first flag is hunger. -/
namespace Talmud.SixtyRunnersAndTheMorningMeal
open Catalog

def paragraph9 : List String := ["א\"ל", "רבה", "לרבא", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "שיתין", "רהיטי", "רהוט", "ולא", "מטו", "לגברא", "דמצפרא", "כרך", "ואמרו", "רבנן", "השכם", "ואכול", "בקיץ", "מפני", "החמה", "ובחורף", "מפני", "הצינה"]
def paragraph10 : List String := ["א\"ל", "דכתיב", "(ישעיהו", "מט,", "י)", "לא", "ירעבו", "ולא", "יצמאו", "ולא", "יכם", "שרב", "ושמש", "לא", "יכם", "שרב", "ושמש", "כיון", "דלא", "ירעבו", "ולא", "יצמאו"]

def words : List String := paragraph9 ++ paragraph10
abbrev protectedFrom (ateInMorning : Bool) (season : Nat) := ateInMorning && (decide (season = 1) || decide (season = 2))
abbrev struck (hungry exposed : Bool) := hungry && exposed

def inPassage (p : Person) : Bool :=
  if p = «rava-b-mari» then decide ((words.drop 2).take 3 = ["לרבא", "בר", "מרי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «morning-meal-questioner-bm107b» then decide ((paragraph9.drop 1).take 1 = ["רבה"]) else
  if p = «isaiah» then decide ((paragraph10.drop 2).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (participant «morning-meal-questioner-bm107b» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «rava-b-mari» = true ∧
     (words.drop 20).take 8 = ["השכם", "ואכול", "בקיץ", "מפני", "החמה", "ובחורף", "מפני", "הצינה"]) ∧
    (protectedFrom true 1 = true ∧ protectedFrom true 2 = true ∧ protectedFrom false 1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (participant «morning-meal-questioner-bm107b» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «rava-b-mari» = true ∧
     (words.drop 45).take 5 = ["כיון", "דלא", "ירעבו", "ולא", "יצמאו"]) ∧
    (struck false e = false ∧ struck true e = e)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SixtyRunnersAndTheMorningMeal

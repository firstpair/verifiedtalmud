import VerifiedTalmud.Catalog
/-! 25a:11–12. The first flag says the blood comes from the animal, the second that it comes from the knife. The verse says “from the blood of the bull”, not from the knife’s blood, so the knife is raised to keep its blood out of the vessel. Abaye says he wipes the knife on the rim of the bowl; wiping it elsewhere is not the practice described. -/
namespace Talmud.KnifeLiftedAndWipedOnTheBowl
open Catalog

def paragraph11 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "השוחט", "צריך", "שיגביה", "סכין", "למעלה", "שנאמר", "(ויקרא", "ד,", "ה)", "ולקח", "מדם", "הפר", "ולא", "מדם", "הפר", "ודבר", "אחר"]
def paragraph12 : List String := ["ודם", "סכין", "במאי", "מקנח", "ליה", "אמר", "אביי", "בשפת", "מזרק", "כדכתיב", "(עזרא", "א,", "י)", "כפורי", "זהב"]

def words : List String := paragraph11 ++ paragraph12
abbrev bloodValid (fromAnimal fromKnife : Bool) : Bool := fromAnimal && !fromKnife
abbrev wipeOk (bowlRim elsewhere : Bool) : Bool := bowlRim

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «abaye» then decide ((words.drop 27).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 5 = ["השוחט", "צריך", "שיגביה", "סכין", "למעלה"]) ∧
    (bloodValid true false = true ∧ bloodValid true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 29).take 2 = ["בשפת", "מזרק"]) ∧
    (wipeOk true e = true ∧ wipeOk false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.KnifeLiftedAndWipedOnTheBowl

import VerifiedTalmud.Catalog
/-! 26b:14–15. The flags mark a warning about contact by other limbs and actual intercourse. Rava excludes a warning about contact without intercourse; Abaye replies that this is mere licentiousness. The flags mark a warning about genital contact without penetration and the view that such contact is the initial stage of intercourse. The exclusion works only for one who defines the initial stage as insertion of the corona. -/
namespace Talmud.WarningAboutOtherLimbs
open Catalog

def paragraph14 : List String := ["אלא", "אמר", "רבא", "פרט", "לשקינא", "לה", "דרך", "אברים", "א\"ל", "אביי", "פריצותא", "בעלמא", "היא", "ופריצותא", "מי", "אסר", "רחמנא"]
def paragraph15 : List String := ["אלא", "אמר", "אביי", "פרט", "לשקינא", "לה", "בנשיקה", "הניחא", "למ\"ד", "העראה", "זו", "הכנסת", "עטרה", "אבל", "נשיקה", "ולא", "כלום", "היא", "היינו", "דאתי", "קרא", "למעוטי", "נשיקה", "אלא", "למאן", "דאמר", "דאמר", "העראה", "זו", "נשיקה", "מאי", "איכא", "למימר"]

def words : List String := paragraph14 ++ paragraph15
abbrev excludedRava (otherLimbs intercourse : Bool) : Bool := otherLimbs && !intercourse
abbrev excludedAbaye (genitalContact contactIsInitialStage : Bool) : Bool := genitalContact && !contactIsInitialStage

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבא", "פרט"]) else
  if p = «abaye» then decide ((words.drop 17).take 4 = ["אלא", "אמר", "אביי", "פרט"]) else
  false

theorem textualCase (l i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["פרט", "לשקינא", "לה", "דרך", "אברים"]) ∧
    (excludedRava l i = true ↔ l = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

theorem consequence (g s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 4 = ["פרט", "לשקינא", "לה", "בנשיקה"]) ∧
    (excludedAbaye g s = true ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.WarningAboutOtherLimbs

import VerifiedTalmud.Catalog
/-! 106a:12–13. Karet applies only to impurity of the body; the second flag, impurity of the food, does not matter. “Take heed”, “lest” and “do not” each mark a prohibition; the first flag marks “take heed”. -/
namespace Talmud.PureOneWhoAteImpureSacrifice
open Catalog

def paragraph12 : List String := ["וטהור", "שאכל", "טמא", "פטור", "שאינו", "חייב", "אלא", "על", "טומאת", "הגוף:"]
def paragraph13 : List String := ["גמ׳", "בשלמא", "העלה", "כתיב", "עונש", "וכתיב", "אזהרה", "עונש", "דכתיב", "(ויקרא", "יז,", "ד)", "ואל", "פתח", "אהל", "מועד", "לא", "הביאו", "אזהרה", "דכתיב", "(דברים", "יב,", "יג)", "השמר", "לך", "פן", "תעלה", "עולותיך", "וכי", "הא", "דא\"ר", "אבין", "א\"ר", "אלעזר", "כל", "מקום", "שנאמר", "השמר", "פן", "ואל", "אינו", "אלא", "לא", "תעשה"]

def words : List String := paragraph12 ++ paragraph13
abbrev liableKaret (bodyImpure foodImpure : Bool) := bodyImpure
abbrev isProhibition (hishamer pen : Bool) := hishamer || pen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 43).take 4 = ["אלעזר", "כל", "מקום", "שנאמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 4 = ["וטהור", "שאכל", "טמא", "פטור"]) ∧
    (liableKaret false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 44).take 10 = ["כל", "מקום", "שנאמר", "השמר", "פן", "ואל", "אינו", "אלא", "לא", "תעשה"]) ∧
    (isProhibition true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PureOneWhoAteImpureSacrifice

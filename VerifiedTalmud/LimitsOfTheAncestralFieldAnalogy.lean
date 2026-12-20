import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22b:8, 22b:9. In the historical rules being compared, a separate verse blocks one proposed inference from ancestral land. Holding the initial comparison fixed, a blocking text prevents that consequence alone. The reply omits modes shared with movables. Exchange illustrates omission, and Shmuel introduces pulling. In the ensuing animal comparison Rabbi Asi, alternatively Rabbi Aḥa, requires the full distance. The beginning of movement and that stricter test can differ. -/
namespace Talmud.LimitsOfTheAncestralFieldAnalogy
open Catalog

def paragraph8 : List String := ["אי", "מה", "שדה", "אחוזה", "חוזרת", "לבעלים", "ביובל", "אף", "עבד", "כנעני", "חוזר", "לבעלים", "ביובל", "תלמוד", "לומר", "(ויקרא", "כה,", "מו)", "לעולם", "בהם", "תעבודו"]
def paragraph9 : List String := ["תנא", "אף", "בחליפין", "ותנא", "דידן", "מילתא", "דליתא", "במטלטלין", "קתני", "מילתא", "דאיתא", "במטלטלין", "לא", "קתני"]
def context22bp7 : List String := ["גמ׳", "מנלן", "דכתיב", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם", "לרשת", "אחוזה", "הקישן", "הכתוב", "לשדה", "אחוזה", "מה", "שדה", "אחוזה", "נקנה", "בכסף", "בשטר", "ובחזקה", "אף", "עבד", "כנעני", "נקנה", "בכסף", "בשטר", "ובחזקה"]
def context22bp10 : List String := ["אמר", "שמואל", "עבד", "כנעני", "נקנה", "במשיכה", "כיצד", "תקפו", "ובא", "אצלו", "קנאו", "קראו", "ובא", "אצלו", "לא", "קנאו"]
def context22bp13 : List String := ["כיצד", "במשיכה", "קורא", "לה", "והיא", "באה", "או", "שהכישה", "במקל", "ורצתה", "לפניו", "כיון", "שעקרה", "יד", "ורגל", "קנאה", "רבי", "אסי", "ואמרי", "לה", "ר'", "אחא", "אומר", "עד", "שתהלך", "לפניו", "מלא", "קומתה"]
def words : List String := paragraph8 ++ paragraph9

def fromField (sharedMode overridden : Bool) := sharedMode && !overridden
def listed (effective movable : Bool) := effective && !movable
def stricter (begun fullDistance : Bool) := begun && fullDistance

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context22bp10.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-asi-animal-motion» then decide ((context22bp13.drop 16).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-aha-animal-motion» then decide ((context22bp13.drop 21).take 2 = ["אחא", "אומר"]) else
  false

theorem boundary (b : Bool) :
    ((context22bp7.drop 12).take 4 = ["הקישן", "הכתוב", "לשדה", "אחוזה"] ∧
     (context22bp7.drop 19).take 4 = ["נקנה", "בכסף", "בשטר", "ובחזקה"] ∧
     (words.drop 1).take 6 = ["מה", "שדה", "אחוזה", "חוזרת", "לבעלים", "ביובל"] ∧
     (words.drop 13).take 2 = ["תלמוד", "לומר"] ∧
     (words.drop 18).take 3 = ["לעולם", "בהם", "תעבודו"]) ∧
    (fromField true b ≠ fromField true false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem omission (b f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-asi-animal-motion» = true ∧
     inPassage «rabbi-aha-animal-motion» = true ∧
     (context22bp13.drop 11).take 5 = ["כיון", "שעקרה", "יד", "ורגל", "קנאה"] ∧
     (context22bp13.drop 23).take 5 = ["עד", "שתהלך", "לפניו", "מלא", "קומתה"] ∧
     (words.drop 21).take 3 = ["תנא", "אף", "בחליפין"] ∧
     (words.drop 30).take 5 = ["מילתא", "דאיתא", "במטלטלין", "לא", "קתני"]) ∧
    (listed true true = false ∧ (stricter b f ≠ b ↔ b = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.LimitsOfTheAncestralFieldAnalogy

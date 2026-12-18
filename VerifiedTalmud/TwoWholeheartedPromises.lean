import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoWholeheartedPromises
open Catalog

/- SOURCE: Nedarim 32a:10–11.
MODELING: The two homilies give separate consequences of the same antecedent. Test their logical conjunction only, without interpreting success as a measured prediction. -/

def first (whole : Prop) (reciprocal : Prop) := whole → reciprocal

def second (whole : Prop) (success : Prop) := whole → success

def attribution10 : List String := ["אמר", "רבי", "יצחק", "כל", "המתמים", "עצמו", "הקב\"ה", "מתמים", "עמו", "שנאמר", "עם", "חסיד", "תתחסד", "עם", "גבר", "תמים", "תתמם", "(תהלים", "יח,", "כו)"]
def attribution11 : List String := ["אמר", "רבי", "הושעיא", "כל", "המתמים", "עצמו", "שעה", "עומדת", "לו", "שנאמר", "התהלך", "לפני", "והיה", "תמים", "(בראשית", "יז,", "א)", "וכתיב", "והיית", "לאב", "המון", "גוים", "(בראשית", "יז,", "ד)"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution10.drop 1).take 2 = ["רבי", "יצחק"]) else
  if p = «rabbi-oshaya» then decide ((attribution11.drop 1).take 2 = ["רבי", "הושעיא"]) else
  false

theorem crosscheck (whole : Prop) (reciprocal : Prop) (success : Prop) : (participant «rabbi-yitzhak» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (first whole reciprocal → second whole success → ¬(reciprocal ↔ success) → ¬whole) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

theorem neitherConsequenceImpliesTheOther (whole : Prop) : (participant «rabbi-yitzhak» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (¬whole → first whole True ∧ second whole False ∧ first whole False ∧ second whole True) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

end Talmud.TwoWholeheartedPromises

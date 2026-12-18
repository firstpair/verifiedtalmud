import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AttachedBasket
open Catalog

/- SOURCE: Bava Batra 85b:3–5.
MODELING: Compare the two basket explanations of the precedent. Model suspension as sufficient attachment and allow attachment without suspension. No general seller-domain rule is inferred. -/

def supports (p : Person) (hung : Prop) (tied : Prop) :=
 (p=«shmuel-(amora)» ∧ (hung)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (hung ∨ tied))

def attribution3 : List String := ["בעא", "מיניה", "רב", "ששת", "מרב", "הונא", "כליו", "של", "לוקח", "ברשות", "מוכר", "קנה", "לוקח", "או", "לא", "אמר", "ליה", "תניתוה", "זרקו", "לה", "לתוך", "חיקה", "או", "לתוך", "קלתה", "הרי", "זו", "מגורשת"]
def attribution5 : List String := ["דאמר", "רב", "יהודה", "אמר", "שמואל", "והוא", "שהיתה", "קלתה", "תלויה", "בה", "ור\"ל", "אמר", "קשורה", "ואע\"פ", "שאינה", "תלויה", "בה", "רב", "אדא", "בר", "אהבה", "אמר", "כגון", "שהיתה", "קלתה", "מונחת", "לה", "בין", "ירכותיה", "רב", "משרשיא", "בריה", "דר'", "אמי", "אמר", "כגון", "שהיה", "בעלה", "מוכר", "קלתות"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((attribution3.drop 0).take 4 = ["בעא", "מיניה", "רב", "ששת"]) else
  if p = «rav-huna» then decide ((attribution3.drop 4).take 2 = ["מרב", "הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution5.drop 0).take 4 = ["דאמר", "רב", "יהודה", "אמר"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution5.drop 17).take 5 = ["רב", "אדא", "בר", "אהבה", "אמר"]) else
  false

theorem contrast (hung : Prop) (tied : Prop) : (participant «rav-sheshet» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (supports «rabbi-shimon-b-lakish» hung tied ∧ ¬supports «shmuel-(amora)» hung tied ↔ tied ∧ ¬hung) := by
  refine ⟨by decide, ?_⟩
  have ne : «shmuel-(amora)» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold supports; grind

theorem intersection (hung : Prop) (tied : Prop) : (participant «rav-sheshet» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (supports «shmuel-(amora)» hung tied ∧ supports «rabbi-shimon-b-lakish» hung tied ↔ hung) := by
  refine ⟨by decide, ?_⟩
  have ne : «shmuel-(amora)» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold supports; grind

end Talmud.AttachedBasket

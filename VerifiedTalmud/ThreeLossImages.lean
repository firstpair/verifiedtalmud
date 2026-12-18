import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThreeLossImages
open Catalog

/- SOURCE: Sanhedrin 22a:19.
MODELING: Keep distinct the homiletic implications for darkness, shortened steps and failing counsel. No converse or empirical claim. -/

def darkness (p : Person) (bereaved : Prop) (dark : Prop) := p=«rabbi-alexandri» ∧ (bereaved → dark)

def stride (bereaved : Prop) (steps : Prop) := bereaved → steps

def advice (p : Person) (bereaved : Prop) (counsel : Prop) := p=«rabbi-abahu» ∧ (bereaved → counsel)

def attribution19 : List String := ["אמר", "רבי", "אלכסנדרי", "כל", "אדם", "שמתה", "אשתו", "בימיו", "עולם", "חשך", "בעדו", "שנאמר", "(איוב", "יח,", "ו)", "אור", "חשך", "באהלו", "ונרו", "עליו", "ידעך", "ר'", "יוסי", "בר", "חנינא", "אמר", "פסיעותיו", "מתקצרות", "שנאמר", "(איוב", "יח,", "ז)", "יצרו", "צעדי", "אונו", "רבי", "אבהו", "אמר", "עצתו", "נופלת", "שנאמר", "(איוב", "יח,", "ז)", "ותשליכהו", "עצתו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution19.drop 21).take 4 = ["ר'", "יוסי", "בר", "חנינא"]) else
  if p = «book-of-job» then decide ((attribution19.drop 12).take 3 = ["(איוב", "יח,", "ו)"]) else
  false

theorem sharedPremise (bereaved : Prop) (dark : Prop) (steps : Prop) (counsel : Prop) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «book-of-job» = true) ∧
    (darkness «rabbi-alexandri» bereaved dark → stride bereaved steps → advice «rabbi-abahu» bereaved counsel → ¬(dark ∧ steps ∧ counsel) → ¬bereaved) := by
  refine ⟨by decide, ?_⟩
  unfold darkness stride advice at *
  grind

theorem separateImages (bereaved : Prop) (dark : Prop) (steps : Prop) (counsel : Prop) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «book-of-job» = true) ∧
    (darkness «rabbi-alexandri» bereaved dark ∧ advice «rabbi-abahu» bereaved counsel ∧ ¬stride bereaved steps ↔ bereaved ∧ dark ∧ counsel ∧ ¬steps) := by
  refine ⟨by decide, ?_⟩
  unfold darkness stride advice at *
  grind

end Talmud.ThreeLossImages

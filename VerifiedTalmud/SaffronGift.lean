import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SaffronGift
open Catalog

/- SOURCE: Gittin 14a:5–8.
MODELING: Assess only acquisition via the specified instruction where the other parties are together. Compare the rejected size exemption with Rav's small saffron case and the large transfer reported through Huna. -/

def three (p : Person) (present : Prop) (ordered : Prop) := p=rav ∧ ordered ∧ present

def hypothesis (small : Prop) (present : Prop) (ordered : Prop) := ordered ∧ (small ∨ present)

def attribution5 : List String := ["א\"ל", "רב", "לרב", "אחא", "ברדלא", "קבא", "דמוריקא", "אית", "לי", "גבך", "יהביה", "לפלוני", "באפיה", "קאמינא", "לך", "דלא", "הדרנא", "בי"]
def attribution7 : List String := ["הא", "אמר", "רב", "חדא", "זימנא", "דאמר", "רב", "הונא", "אמר", "רב", "מנה", "לי", "בידך", "תנהו", "לו", "לפלוני", "במעמד", "שלשתן", "קנה"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-bardela» then decide ((attribution5.drop 2).take 3 = ["לרב", "אחא", "ברדלא"]) else
  if p = «rav-huna» then decide ((attribution7.drop 6).take 2 = ["רב", "הונא"]) else
  false

theorem valueOfTheSmallerCase (small : Prop) (present : Prop) (ordered : Prop) : (participant «rav-aha-bardela» = true ∧
     participant «rav-huna» = true) ∧
    (hypothesis small present ordered ∧ ¬three rav present ordered ↔ ordered ∧ small ∧ ¬present) := by
  refine ⟨by decide, ?_⟩
  unfold three hypothesis at *
  grind

theorem independenceOfSize (present : Prop) (ordered : Prop) : (participant «rav-aha-bardela» = true ∧
     participant «rav-huna» = true) ∧
    (ordered → ((hypothesis True present ordered ↔ hypothesis False present ordered) ↔ three rav present ordered)) := by
  refine ⟨by decide, ?_⟩
  unfold three hypothesis at *
  grind

end Talmud.SaffronGift

import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TerumaPairs
open Catalog

/- SOURCE: Pesachim 14a:4–5.
MODELING: Yosei’s report on burning teruma with an impure portion. The other is either pure or doubtful. Compare requirements of separate burning and hold Passover conditions fixed. -/

def separate (p : Person) (doubt : Prop) :=
 (p=Person.eliezer ∧ (True)) ∨ (p=«rabbi-yehoshua-b-hananyah» ∧ (¬doubt))

def attribution4 : List String := ["אמר", "רבי", "מאיר", "מדבריהם", "למדנו", "ששורפין", "תרומה", "טהורה", "עם", "הטמאה", "בפסח", "א\"ר", "יוסי", "אינה", "היא", "המדה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution4.drop 0).take 3 = ["אמר", "רבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution4.drop 11).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem contrast (doubt : Prop) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (separate Person.eliezer doubt ∧ ¬separate «rabbi-yehoshua-b-hananyah» doubt ↔ doubt) := by
  refine ⟨by decide, ?_⟩
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold separate; grind

theorem intersection (doubt : Prop) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (separate Person.eliezer doubt ∧ separate «rabbi-yehoshua-b-hananyah» doubt ↔ ¬doubt) := by
  refine ⟨by decide, ?_⟩
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold separate; grind

end Talmud.TerumaPairs

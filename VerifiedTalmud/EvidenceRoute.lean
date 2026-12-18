import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EvidenceRoute
open Catalog

/- SOURCE: Bava Metzia 83a:5–8.
MODELING: Rava’s market and wine examples supply two grounds for expecting evidence under Issi’s rule. Use a positive flag for public notoriety as in the four hundred pitchers case. No numeric cutoff is inferred. -/

def enough (p : Person) (seen proof oath : Prop) :=
  p=«issi-b-yehudah» ∧ ((seen ∧ proof) ∨ (¬seen ∧ oath))
def application (p : Person) (crowd publicCase proof oath : Prop) :=
  p=rava ∧ enough «issi-b-yehudah» (crowd ∨ publicCase) proof oath

def attribution6 : List String := ["ההוא", "גברא", "דהוה", "קא", "מעבר", "חביתא", "דחמרא", "בריסתקא", "דמחוזא", "ותברה", "בזיזא", "דמחוזא", "אתא", "לקמיה", "דרבא", "א\"ל", "ריסתקא", "דמחוזא", "שכיחי", "בה", "אינשי", "זיל", "אייתי", "ראיה", "ואיפטר", "א\"ל", "רב", "יוסף", "בריה", "כמאן", "כאיסי", "א\"ל", "אין", "כאיסי", "וסבירא", "לן", "כוותיה"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution6.drop 14).take 1 = ["דרבא"]) else
  if p = «rav-yosef-b-rava» then decide ((attribution6.drop 26).take 3 = ["רב", "יוסף", "בריה"]) else
  false

theorem both (pr o : Prop) : (participant «rava» = true ∧
     participant «rav-yosef-b-rava» = true) ∧
    ((∀ s : Prop, enough «issi-b-yehudah» s pr o) ↔ pr ∧ o) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; have a := h True; have b := h False; unfold enough at *; grind
  · unfold enough; grind

theorem switch (c : Prop) : (participant «rava» = true ∧
     participant «rav-yosef-b-rava» = true) ∧
    ((application rava c False False True ∧ ¬application rava c True False True) ↔ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold application enough; grind

end Talmud.EvidenceRoute

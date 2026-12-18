import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EgyptianGrandson
open Catalog
set_option autoImplicit false

def family (p : Person) (f s g : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (f=1 ∧ s=f+1 ∧ g=s+1)

def attribution9 : List String := ["וכי", "תימא", "הנך", "אזדו", "והני", "אחריני", "נינהו", "והתניא", "אמר", "רבי", "יהודה", "מנימין", "גר", "המצרי", "היה", "לי", "חבר", "מתלמידי", "ר'", "עקיבא", "אמר", "מנימין", "גר", "המצרי", "אני", "מצרי", "ראשון", "ונשאתי", "מצרית", "ראשונה", "אשיא", "לבני", "מצרית", "שניה", "כדי", "שיהא", "בן", "בני", "מותר", "לבא", "בקהל"]

def participant (p : Person) : Bool :=
  if p = «minyamin-egyptian-sotah» then decide ((attribution9.drop 20).take 4 = ["אמר", "מנימין", "גר", "המצרי"]) else
  if p = «rabbi-akiva» then decide ((attribution9.drop 18).take 2 = ["ר'", "עקיבא"]) else
  false

theorem boundary (f s g : Nat) (h : family «rabbi-yehudah-b-ilai» f s g) : (participant «minyamin-egyptian-sotah» = true ∧
     participant «rabbi-akiva» = true) ∧
    (s<3 ∧ g≥3 ∧ g-3=0) := by
  refine ⟨by decide, ?_⟩
  unfold family at *
  grind

theorem delay (f s g k : Nat) (h : family «rabbi-yehudah-b-ilai» f s g) : (participant «minyamin-egyptian-sotah» = true ∧
     participant «rabbi-akiva» = true) ∧
    ((3≤f+k ↔ g≤f+k) ∧ (3≤s+k ↔ 0<k)) := by
  refine ⟨by decide, ?_⟩
  unfold family at *
  grind

end Talmud.EgyptianGrandson

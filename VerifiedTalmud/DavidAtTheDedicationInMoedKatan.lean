import VerifiedTalmud.Catalog
import VerifiedTalmud.DavidsForgivenessAndIsraels
/-! 9a:15. The twenty-seven words of the citation match the earlier account exactly. In its distinction between the two recipients the personal reading is available for David alone. In the parallel reading, two candidates satisfying the personal reference must coincide, and neither can satisfy that reference in the national reading. This leaves the collective assurance intact. -/
namespace Talmud.DavidAtTheDedicationInMoedKatan
open Catalog

def words : List String := ["יצתה", "בת", "קול", "ואמרה", "להם", "כולכם", "מזומנין", "לחיי", "העולם", "הבא", "ומנלן", "דאחיל", "להו", "דתני", "תחליפא", "(מלכים", "א", "ח,", "סו)", "ביום", "השמיני", "שלח", "את", "העם", "ויברכו", "את", "המלך", "וילכו", "לאהליהם", "שמחים", "וטובי", "לב", "על", "כל", "הטובה", "אשר", "עשה", "ה'", "לדוד", "עבדו", "ולישראל", "עמו"]

open DavidsForgivenessAndIsraels

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 38).take 1 = ["לדוד"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «king-david» = true ∧
     (words.drop 19).take 5 = ["ביום", "השמיני", "שלח", "את", "העם"] ∧
     (words.drop 38).take 4 = ["לדוד", "עבדו", "ולישראל", "עמו"]) ∧
    ((Talmud.DavidAtTheDedicationInMoedKatan.words.drop 15).take 27 = (DavidsForgivenessAndIsraels.words.drop 2).take 27 ∧ (applies p false = true ↔ p = «king-david»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simpa using (DavidsForgivenessAndIsraels.consequence p false).2

theorem consequence (p q : Person) (a b : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 5).take 5 = ["כולכם", "מזומנין", "לחיי", "העולם", "הבא"] ∧
     (words.drop 32).take 10 = ["על", "כל", "הטובה", "אשר", "עשה", "ה'", "לדוד", "עבדו", "ולישראל", "עמו"]) ∧
    (applies p a = true → applies q b = true → p = q ∧ a = b ∧ applies p true = false) := by
  refine ⟨by decide, ?_⟩
  rw [(DavidsForgivenessAndIsraels.consequence p a).2,(DavidsForgivenessAndIsraels.consequence q b).2]
  rintro ⟨rfl,rfl⟩ ⟨rfl,rfl⟩; decide

end Talmud.DavidAtTheDedicationInMoedKatan

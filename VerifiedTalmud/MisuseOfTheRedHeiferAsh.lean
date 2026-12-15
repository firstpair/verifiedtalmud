import VerifiedTalmud.Catalog
/-! 52a:2–3. The flags mark the stage when people treated the ash with contempt and the later reversal. Rav Ashi: they decreed misuse on the ash when people used it on wounds. Same flags. When people avoided sprinkling out of doubt, they restored Torah law with no misuse on the ash. -/
namespace Talmud.MisuseOfTheRedHeiferAsh
open Catalog

def paragraph2 : List String := ["אמר", "רב", "אשי", "שתי", "תקנות", "הואי", "דאורייתא", "בה", "מועלין", "באפרה", "אין", "מועלין", "כיון", "דחזו", "דקא", "מזלזלי", "בה", "וקא", "עבדי", "מיניה", "למכתן", "גזרו", "ביה", "מעילה"]
def paragraph3 : List String := ["כיון", "דחזו", "דקא", "פרשי", "מספק", "הזאות", "אוקמוה", "אדאורייתא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev meilaOnAsh (contemptStage reverted : Bool) : Bool := contemptStage && !reverted

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 21).take 3 = ["גזרו", "ביה", "מעילה"]) ∧
    (meilaOnAsh true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 24).take 6 = ["כיון", "דחזו", "דקא", "פרשי", "מספק", "הזאות"]) ∧
    (meilaOnAsh c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MisuseOfTheRedHeiferAsh

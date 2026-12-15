import VerifiedTalmud.Catalog
/-! 106a:2–3. The flags say the first and the final washing were skipped. Rav Dimi says neglect of the first waters led to a Jew being fed pork. Neglect of the final waters led to a woman being divorced from her husband: each neglect brought its own mishap. -/
namespace Talmud.FirstWatersAndLastWaters
open Catalog

def paragraph2 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "מים", "הראשונים", "האכילו", "בשר", "חזיר"]
def paragraph3 : List String := ["אחרונים", "הוציאו", "את", "האשה", "מבעלה"]

def words : List String := paragraph2 ++ paragraph3
abbrev mishaps (skippedFirst skippedLast : Bool) : Nat := (if skippedFirst then 1 else 0) + (if skippedLast then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 5).take 5 = ["מים", "הראשונים", "האכילו", "בשר", "חזיר"]) ∧
    (mishaps true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 10).take 5 = ["אחרונים", "הוציאו", "את", "האשה", "מבעלה"]) ∧
    (mishaps false true = 1 ∧ mishaps true true = 2 ∧ mishaps false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstWatersAndLastWaters

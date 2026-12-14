import VerifiedTalmud.Catalog
/-! 13b:1–2. The flag marks a grown woman. A grown woman may not, since it harms her prospects of marriage; the Gemara infers that a younger girl may. The first flag marks hot water, the second that only a finger is put in. Rav Ḥisda forbids hot water even for a finger, so the baraita cannot speak of bathing in hot water. -/
namespace Talmud.GrownMournerAndHotWater
open Catalog

def paragraph1 : List String := ["אין", "הבוגרת", "רשאה", "לנוול", "את", "עצמה", "בימי", "אבל", "אביה", "הא", "נערה", "רשאה"]
def paragraph2 : List String := ["מאי", "לאו", "ברחיצה", "ובמאי", "אילימא", "בחמין", "אין", "הבוגרת", "רשאה", "והאמר", "רב", "חסדא", "אבל", "אסור", "להושיט", "אצבעו", "בחמין", "אלא", "לאו", "בצונן", "לא", "אכיחול", "ופירכוס"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayNeglect (grown : Bool) : Bool := !grown
abbrev mournerMayUse (hot fingerOnly : Bool) : Bool := !hot

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 21).take 3 = ["והאמר", "רב", "חסדא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["אין", "הבוגרת", "רשאה", "לנוול", "את", "עצמה"]) ∧
    (mayNeglect g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 24).take 5 = ["אבל", "אסור", "להושיט", "אצבעו", "בחמין"]) ∧
    (mournerMayUse true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GrownMournerAndHotWater

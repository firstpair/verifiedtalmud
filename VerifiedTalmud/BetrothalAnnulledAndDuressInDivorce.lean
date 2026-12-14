import VerifiedTalmud.Catalog
/-! 3a:4–5. Rav Ashi’s answer to Ravina: they deemed the intercourse licentious. The flags mark money, intercourse, and the Sages’ annulment. On the second version, Rava holds that duress counts for divorce too: a husband prevented by duress from returning does not make the bill effective. The first flag marks duress, the second Rava’s view. -/
namespace Talmud.BetrothalAnnulledAndDuressInDivorce
open Catalog

def paragraph4 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "תינח", "קדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר", "שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]
def paragraph5 : List String := ["איכא", "דאמרי", "אמר", "רבא", "וכן", "לענין", "גיטין", "אלמא", "קסבר", "רבא", "יש", "אונס", "בגיטין"]

def words : List String := paragraph4 ++ paragraph5
abbrev betrothalVoid (byMoney byIntercourse annulled : Bool) := annulled && (byMoney || byIntercourse)
abbrev getValid (diedOrDuress duressCounts : Bool) := !diedOrDuress || !duressCounts

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase (m i : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]) ∧
    (betrothalVoid false true true = true ∧ betrothalVoid m i false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 5 = ["קסבר", "רבא", "יש", "אונס", "בגיטין"]) ∧
    (getValid true true = false ∧ getValid false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BetrothalAnnulledAndDuressInDivorce

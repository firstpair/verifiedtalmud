import VerifiedTalmud.Catalog
/-! 41a:9–10. The derivation is attributed to Rava or, alternatively, to Ḥizkiya. Both are recorded without choosing. A true flag means the witnesses can claim that they came only to forbid her to her husband. -/
namespace Talmud.AcceptingDeathAndRefutedWitnesses
open Catalog

def paragraph9 : List String := ["התיר", "עצמו", "למיתה:", "מנא", "לן", "אמר", "רבא", "ואיתימא", "חזקיה", "אמר", "קרא", "(דברים", "יז,", "ו)", "יומת", "המת", "עד", "שיתיר", "עצמו", "למיתה"]
def paragraph10 : List String := ["אמר", "רב", "חנן", "עדי", "נערה", "המאורסה", "שהוזמו", "אין", "נהרגין", "מתוך", "שיכולים", "לומר", "לאוסרה", "על", "בעלה", "באנו"]

def words : List String := paragraph9 ++ paragraph10
abbrev candidates : List Person := [«rava», «hizkiyah-b-hiyya»]
abbrev killed (otherAim : Bool) := !otherAim

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 2 = ["אמר", "רבא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 8).take 1 = ["חזקיה"]) else
  if p = «rav-hanan» then decide ((words.drop 22).take 1 = ["חנן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-hanan» = true ∧
     (words.drop 14).take 6 = ["יומת", "המת", "עד", "שיתיר", "עצמו", "למיתה"]) ∧
    (candidates.length = 2 ∧ candidates.head? = some «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-hanan» = true ∧
     (words.drop 27).take 9 = ["אין", "נהרגין", "מתוך", "שיכולים", "לומר", "לאוסרה", "על", "בעלה", "באנו"]) ∧
    (killed o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AcceptingDeathAndRefutedWitnesses

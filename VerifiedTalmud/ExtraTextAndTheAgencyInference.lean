import VerifiedTalmud.Catalog
/-! 43a:4–7. Compare blocking the pair as a source with using a further clause for the general rule. Group inadvertence and mistake in one flag. Test only the enumerated exclusions, without asserting liability. -/
namespace Talmud.ExtraTextAndTheAgencyInference
open Catalog

def paragraph4 : List String := ["אשכחן", "גבי", "שחוטי", "חוץ", "בכל", "התורה", "מנלן", "דיליף", "משחוטי", "חוץ"]
def paragraph5 : List String := ["אדיליף", "משחוטי", "חוץ", "ניליף", "מהנך", "הדר", "כתב", "רחמנא", "(ויקרא", "יז,", "ד)", "ונכרת", "האיש", "ההוא", "אם", "אינו", "ענין", "לגופו", "תנהו", "ענין", "לכל", "התורה", "כולה"]
def paragraph6 : List String := ["ולמ\"ד", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדים", "הני", "ההוא", "ההוא", "מאי", "דריש", "בהו", "חד", "למעוטי", "שנים", "שאוחזים", "בסכין", "ושוחטים", "וחד", "הוא", "ולא", "אנוס", "הוא", "ולא", "שוגג", "הוא", "ולא", "מוטעה"]
def paragraph7 : List String := ["ואידך", "מהוא", "ההוא", "ואידך", "הוא", "ההוא", "לא", "דריש"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev generalGround (pairTeaches spareClause : Bool) := !pairTeaches || spareClause
abbrev localReadings (shared forced mistaken : Bool) := shared || forced || mistaken

theorem textualCase (p : Bool) :
    ((words.drop 10).take 5 = ["אדיליף", "משחוטי", "חוץ", "ניליף", "מהנך"] ∧
     (words.drop 24).take 9 = ["אם", "אינו", "ענין", "לגופו", "תנהו", "ענין", "לכל", "התורה", "כולה"]) ∧
    (generalGround p true ≠ generalGround p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s f m : Bool) :
    ((words.drop 46).take 6 = ["חד", "למעוטי", "שנים", "שאוחזים", "בסכין", "ושוחטים"] ∧
     (words.drop 53).take 9 = ["הוא", "ולא", "אנוס", "הוא", "ולא", "שוגג", "הוא", "ולא", "מוטעה"]) ∧
    (localReadings s f m = false ↔ s = false ∧ f = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> cases m <;> decide

end Talmud.ExtraTextAndTheAgencyInference

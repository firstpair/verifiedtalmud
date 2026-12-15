import VerifiedTalmud.Catalog
/-! 46b:25–26. Rava: they come to be eaten, and the rule is a decree because of Rabba, not for his reason but from a verse. The first flag marks the comparison to first fruits, the second that the loaves are eaten. “From your dwellings you shall bring two loaves of waving… first fruits”: as first fruits come alone, so the two loaves may come alone. The flag marks that they are eaten. -/
namespace Talmud.TwoLoavesComeForEating
open Catalog

def paragraph25 : List String := ["רבא", "אמר", "לאכילה", "אתיין", "וגזירה", "משום", "דרבה", "ולאו", "מטעמיה", "אלא", "מקרא"]
def paragraph26 : List String := ["ואמר", "רבא", "מנא", "אמינא", "לה", "דכתיב", "(ויקרא", "כג,", "יז)", "ממושבותיכם", "תביאו", "לחם", "תנופה", "[וגו']", "בכורים", "לה'", "מה", "בכורים", "בפני", "עצמן", "אף", "שתי", "הלחם", "בפני", "עצמן", "ומינה", "מה", "בכורים", "לאכילה", "אף", "שתי", "הלחם", "נמי", "לאכילה"]

def words : List String := paragraph25 ++ paragraph26
abbrev aloneLike (bikkurimAlone eaten : Bool) : Bool := bikkurimAlone && eaten
abbrev heldBy (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["לאכילה", "אתיין", "וגזירה", "משום", "דרבה"]) ∧
    (heldBy «rava» = true ∧ aloneLike true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 9 = ["מה", "בכורים", "בפני", "עצמן", "אף", "שתי", "הלחם", "בפני", "עצמן"]) ∧
    (aloneLike b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoLoavesComeForEating

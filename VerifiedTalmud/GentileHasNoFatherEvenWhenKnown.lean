import VerifiedTalmud.Catalog
/-! 98a:2–3. The first flag marks conception before conversion, the second that the father is known. Rava says paternity is disregarded even when known; it counts only for one conceived in sanctity. Twins from one drop surely share a father, yet if conceived before conversion they neither perform ḥalitza nor levirate marriage, so even certain paternity is disregarded. -/
namespace Talmud.GentileHasNoFatherEvenWhenKnown
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "הא", "דאמור", "רבנן", "אין", "אב", "למצרי", "לא", "תימא", "משום", "דשטופי", "בזמה", "דלא", "ידיע", "אבל", "ידיע", "חיישינן", "אלא", "אפילו", "דידיע", "נמי", "לא", "חיישינן"]
def paragraph3 : List String := ["דהא", "שני", "אחין", "תאומים", "דטפה", "אחת", "היה", "ונחלקה", "לשתים", "וקתני", "סיפא", "לא", "חולצין", "ולא", "מייבמין", "ש\"מ", "אפקורי", "אפקריה", "רחמנא", "לזרעיה", "דכתיב", "(יחזקאל", "כג,", "כ)", "בשר", "חמורים", "בשרם", "וזרמת", "סוסים", "זרמתם"]

def words : List String := paragraph2 ++ paragraph3
abbrev paternalKin (conceivedAsGentile fatherKnown : Bool) : Bool := !conceivedAsGentile

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "הא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["אלא", "אפילו", "דידיע", "נמי", "לא", "חיישינן"]) ∧
    (paternalKin true k = false ∧ paternalKin false true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (g k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 35).take 4 = ["לא", "חולצין", "ולא", "מייבמין"]) ∧
    (paternalKin true true = false ∧ paternalKin g k = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases k <;> decide

end Talmud.GentileHasNoFatherEvenWhenKnown

import VerifiedTalmud.Catalog
/-! 17a:13–17b:1. Preserve the distinction between order of entry into a household and ordinal number of a woman’s own marriage. -/
namespace Talmud.TwoWidowOrdinals
open Catalog

def opening : List String := ["גמ׳", "אמר", "רב", "נחמן", "מאן", "דתני", "ראשונה", "לא", "משתבש", "מאן", "דתני", "שניה", "לא", "משתבש", "מאן", "דתני"]
def nextPage : List String := ["ראשונה", "לא", "משתבש", "מאי", "ראשונה", "ראשונה", "לנפילה", "ומאן", "דתני", "שניה", "לא", "משתבש", "מאי", "שניה", "שניה", "לנשואין", "מי", "לא", "עסקינן", "דיבם", "ואח\"כ", "כנס", "אלא", "מאי", "שניה", "שניה", "בנשואין"]

def forms (p : Person) := if p = «rav-nachman-b-yaakov» then [opening[6]?,opening[11]?] else []
def sameWords (p : Person) := if p = «rav-nachman-b-yaakov» then [nextPage[0]?,nextPage[9]?] else []
theorem continuity : forms «rav-nachman-b-yaakov» = [some "ראשונה",some "שניה"] ∧
    sameWords «rav-nachman-b-yaakov» = forms «rav-nachman-b-yaakov» ∧ (opening.take 9).drop 7 = (opening.drop 12).take 2 := by decide
theorem change : nextPage[15]? = some "לנשואין" ∧ nextPage[26]? = some "בנשואין" ∧
    (forms «rav-nachman-b-yaakov»)[1]? = some (nextPage[25]?) := by decide
def rank (p : Person) (earlier : Nat) := if p = «rav-nachman-b-yaakov» then earlier+1 else 0
theorem personal (n : Nat) : rank «rav-nachman-b-yaakov» n = 2 ↔ n = 1 := by simp [rank]

end Talmud.TwoWidowOrdinals

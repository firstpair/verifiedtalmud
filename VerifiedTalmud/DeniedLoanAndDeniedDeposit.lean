import VerifiedTalmud.Catalog
/-! 40b:19–20. The first flag records a denial of the whole claim, the second that he may only be putting off payment until he has the means. The first flag marks a deposit rather than a loan, the second that the denial was proven false. He is taken as the earlier sage of that name, a student of Rav Ḥisda. -/
namespace Talmud.DeniedLoanAndDeniedDeposit
open Catalog

def paragraph19 : List String := ["אדרבה", "חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בעל", "חובו", "אשתמוטי", "הוא", "דקא", "משתמיט", "ליה", "סבר", "עד", "דהוה", "לי", "ופרענא", "ליה"]
def paragraph20 : List String := ["תדע", "דאמר", "רב", "אידי", "בר", "אבין", "אמר", "רב", "חסדא", "הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]

def words : List String := paragraph19 ++ paragraph20
abbrev presumedTruthful (deniesAll evading : Bool) := deniesAll && !evading
abbrev disqualified (deposit provenFalse : Bool) := deposit && provenFalse

def inPassage (p : Person) : Bool :=
  if p = «rav-idi-b-avin-(i)» then decide ((words.drop 22).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  if p = «rav-chisda» then decide ((words.drop 26).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-idi-b-avin-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 1).take 8 = ["חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בעל", "חובו"]) ∧
    (presumedTruthful true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-idi-b-avin-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 29).take 7 = ["הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]) ∧
    (disqualified false p = false ∧ (disqualified true p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DeniedLoanAndDeniedDeposit

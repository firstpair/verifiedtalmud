import VerifiedTalmud.Catalog
/-! 63a:8–9. Code the first Adar as one and the second as two. Rabbi Yehuda writes the first Adar plainly and the second as “the second”, so plain Adar is the first. Same coding. For Rabbi Meir, abbreviated ר״מ and not modeled, plain Adar is the second when the speaker knows the year is a leap year, and the first when he does not. -/
namespace Talmud.PlainAdarInALeapYear
open Catalog

def paragraph8 : List String := ["לימא", "מתני'", "רבי", "יהודה", "היא", "דתניא", "אדר", "הראשון", "כותב", "אדר", "הראשון", "אדר", "שני", "כותב", "אדר", "סתם", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "אדר", "הראשון", "כותב", "סתם", "אדר", "שני", "כותב", "תיניין"]
def paragraph9 : List String := ["אמר", "אביי", "אפילו", "תימא", "ר\"מ", "הא", "דידע", "דמעברא", "שתא", "הא", "דלא", "ידע"]

def words : List String := paragraph8 ++ paragraph9
abbrev plainAdar (yehudaView knowsLeapYear : Bool) : Nat := if yehudaView then 1 else if knowsLeapYear then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «abaye» then decide ((words.drop 29).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 4 = ["אדר", "שני", "כותב", "תיניין"]) ∧
    (plainAdar true k = 1) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 7 = ["הא", "דידע", "דמעברא", "שתא", "הא", "דלא", "ידע"]) ∧
    (plainAdar false true = 2 ∧ plainAdar false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlainAdarInALeapYear

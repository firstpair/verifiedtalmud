import VerifiedTalmud.Catalog
/-! 174a:14–15. Code 1 is Rav Pappa’s reason: repaying a creditor is a mitzva, and minors are not obligated in mitzvot. The flag marks orphans who are minors. Code 2 is his reason: perhaps the father had already paid with bundles of coins, which the orphans will find when they grow up. Both Sages exempt the minors, for different reasons. -/
namespace Talmud.GuarantorForMinorOrphans
open Catalog

def paragraph14 : List String := ["א\"ר", "פפא", "פריעת", "בע\"ח", "מצוה", "ויתמי", "לאו", "בני", "מיעבד", "מצוה", "נינהו"]
def paragraph15 : List String := ["ורב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אימר", "צררי", "אתפסיה"]

def words : List String := paragraph14 ++ paragraph15
abbrev payNow (minor : Bool) : Bool := !minor
abbrev reason (p : Person) : Nat := if p = «rav-pappa» then 1 else if p = «rav-huna-b-r-yehoshua» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["א\"ר", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 11).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 5).take 6 = ["ויתמי", "לאו", "בני", "מיעבד", "מצוה", "נינהו"]) ∧
    (payNow true = false ∧ reason «rav-pappa» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 17).take 3 = ["אימר", "צררי", "אתפסיה"]) ∧
    (reason «rav-huna-b-r-yehoshua» = 2 ∧ reason «rav-huna-b-r-yehoshua» ≠ reason «rav-pappa» ∧ payNow false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuarantorForMinorOrphans

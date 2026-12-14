import VerifiedTalmud.Catalog
/-! 69b:3–5. The first flag marks Rabbi Yoḥanan’s view, the second his ruling that brothers who divide are purchasers. Rabbi Yoḥanan therefore rejects retroactive clarification. Rabbi Yehuda is not linked. Rav Asi, who cites Rabbi Yoḥanan, is identified with the amora Rabbi Assi; the identification is assumed. The first flag marks brothers who divided an inheritance, the second their status as purchasers; purchasers return the land in the Jubilee. -/
namespace Talmud.BrothersWhoDividedArePurchasers
open Catalog

def paragraph3 : List String := ["אמרי", "סוף", "סוף", "אמאי", "קא", "אפכת", "לה", "למתניתין", "משום", "דקשיא", "דר'", "יהודה", "אדר'", "יהודה", "השתא", "נמי", "קשיא", "דר'", "יוחנן", "אדרבי", "יוחנן"]
def paragraph4 : List String := ["דאמרת", "לר'", "יוחנן", "לא", "תימא", "כל", "הנלקט", "אלא", "אימא", "כל", "המתלקט", "אלמא", "אית", "ליה", "ברירה", "והא", "רבי", "יוחנן", "לית", "ליה", "ברירה"]
def paragraph5 : List String := ["דאמר", "רב", "אסי", "א\"ר", "יוחנן", "האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev retroactiveClarification (yochananView : Bool) (brothersAsPurchasers : Bool) := !yochananView || !brothersAsPurchasers
abbrev returnedInJubilee (brothersDivided purchasers : Bool) := brothersDivided && purchasers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 3 = ["א\"ר", "יוחנן", "האחין"]) else
  if p = «rabbi-assi» then decide ((words.drop 42).take 3 = ["דאמר", "רב", "אסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 21).take 21 = ["דאמרת", "לר'", "יוחנן", "לא", "תימא", "כל", "הנלקט", "אלא", "אימא", "כל", "המתלקט", "אלמא", "אית", "ליה", "ברירה", "והא", "רבי", "יוחנן", "לית", "ליה", "ברירה"]) ∧
    (retroactiveClarification true true = false ∧ retroactiveClarification false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 47).take 8 = ["האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"]) ∧
    (returnedInJubilee true true = true ∧ returnedInJubilee false p = false ∧ returnedInJubilee b false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.BrothersWhoDividedArePurchasers

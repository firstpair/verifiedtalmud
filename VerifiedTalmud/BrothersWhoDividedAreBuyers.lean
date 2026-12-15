import VerifiedTalmud.Catalog
/-! 57a:1–2. The flags mark that heirs who divide count as buyers and that the brothers divided. Then each is a buyer of his share and they return the portions to each other at the Jubilee. The flags mark that the field came by sale and that it came by inheritance. Without his ruling one might say that only sold fields return at the Jubilee, not inheritance or gift. -/
namespace Talmud.BrothersWhoDividedAreBuyers
open Catalog

def paragraph1 : List String := ["ואזדא", "ר'", "יוחנן", "לטעמיה", "דא\"ר", "אסי", "א\"ר", "יוחנן", "האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"]
def paragraph2 : List String := ["וצריכי", "דאי", "אשמעינן", "הכא", "בהא", "קאמר", "ר'", "יוחנן", "דומיא", "דבנך", "מה", "בנך", "בברור", "לך", "אף", "שורך", "וצאנך", "בברור", "לך", "אבל", "שדה", "מכר", "הוא", "דאמר", "רחמנא", "ליהדר", "ביובל", "ירושה", "ומתנה", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev brothersReturn (buyersView divided : Bool) : Bool := buyersView && divided
abbrev returnsWithoutHim (sale inheritance : Bool) : Bool := sale && !inheritance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (v d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 8 = ["האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"]) ∧
    (brothersReturn v d = true ↔ v = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases d <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 10 = ["שדה", "מכר", "הוא", "דאמר", "רחמנא", "ליהדר", "ביובל", "ירושה", "ומתנה", "לא"]) ∧
    (returnsWithoutHim s i = true ↔ s = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.BrothersWhoDividedAreBuyers

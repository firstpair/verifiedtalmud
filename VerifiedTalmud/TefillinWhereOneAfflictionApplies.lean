import VerifiedTalmud.Catalog
/-! 37b:5–7. In a place fit to become impure through one kind of affliction: the arm has flesh only, the upper head hair only. The first flag marks flesh, the second hair. There is both flesh and hair there, so two kinds of affliction apply. -/
namespace Talmud.TefillinWhereOneAfflictionApplies
open Catalog

def paragraph5 : List String := ["גובה", "שבראש", "מנלן", "דת\"ר", "בין", "עיניך", "זו", "גובה", "שבראש", "אתה", "אומר", "זו", "גובה", "שבראש", "או", "אינו", "אלא", "בין", "עיניך", "ממש", "נאמר", "כאן", "בין", "עיניך", "ונאמר", "להלן", "(דברים", "יד,", "א)", "לא", "תשימו", "קרחה", "בין", "עיניכם", "למת", "מה", "להלן", "בגובה", "שבראש", "מקום", "שעושה", "קרחה", "אף", "כאן", "בגובה", "של", "ראש", "מקום", "שעושה", "קרחה"]
def paragraph6 : List String := ["ר'", "יהודה", "אומר", "אינו", "צריך", "אמרה", "תורה", "הנח", "תפילין", "ביד", "הנח", "תפילין", "בראש", "מה", "להלן", "במקום", "הראוי", "ליטמא", "בנגע", "אחד", "אף", "כאן", "במקום", "הראוי", "ליטמא", "בנגע", "אחד"]
def paragraph7 : List String := ["לאפוקי", "בין", "עיניך", "דאיכא", "בשר", "ושער", "דאיכא", "שער", "לבן", "ואיכא", "נמי", "שער", "צהוב:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev nigaKinds (flesh hair : Bool) : Nat := (if flesh then 1 else 0) + (if hair then 1 else 0)
abbrev fitPlace (flesh hair : Bool) : Bool := nigaKinds flesh hair == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 51).take 4 = ["יהודה", "אומר", "אינו", "צריך"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 65).take 5 = ["במקום", "הראוי", "ליטמא", "בנגע", "אחד"]) ∧
    (fitPlace true false = true ∧ fitPlace false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 77).take 6 = ["לאפוקי", "בין", "עיניך", "דאיכא", "בשר", "ושער"]) ∧
    (nigaKinds true true = 2 ∧ fitPlace true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TefillinWhereOneAfflictionApplies

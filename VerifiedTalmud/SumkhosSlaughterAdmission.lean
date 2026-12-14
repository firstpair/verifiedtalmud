import VerifiedTalmud.Catalog
/-! 75b:14–16. Though he admitted the theft only because of witnesses, his admission of slaughter counts and exempts him; for Sumakhos it does not. The first flag takes the Rabbis’ view, the second says the theft admission came only because of the witnesses. The first witnesses, found conspiring, pay the double payment; the thief pays the rest of the fivefold for an ox and the fourfold for a sheep, three and two. -/
namespace Talmud.SumkhosSlaughterAdmission
open Catalog

def paragraph14 : List String := ["דרבנן", "סברי", "אע\"ג", "דהודאה", "דגניבה", "מחמת", "עדים", "הוא", "דקא", "מודה", "הודאה", "דטביחה", "הודאה", "היא", "ופטור"]
def paragraph15 : List String := ["וסומכוס", "סבר", "כיון", "דהודאה", "דגניבה", "מחמת", "עדים", "הוא", "דקא", "מודה", "דטביחה", "לאו", "הודאה"]
def paragraph16 : List String := ["והנך", "עדים", "קמאי", "דאזמינהו", "משלמין", "תשלומי", "כפל", "והוא", "משלם", "שלשה", "לפר", "ושנים", "לאיל"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev exempt (rabbisView theftAdmittedOnlyForWitnesses : Bool) : Bool := rabbisView || !theftAdmittedOnlyForWitnesses
abbrev thiefPays (multiple doubled : Nat) : Nat := multiple - doubled

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 15).take 2 = ["וסומכוס", "סבר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 10).take 5 = ["הודאה", "דטביחה", "הודאה", "היא", "ופטור"]) ∧
    (exempt true w = true ∧ exempt false true = false ∧ exempt false false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «sumkhos» = true ∧
     (words.drop 35).take 6 = ["והוא", "משלם", "שלשה", "לפר", "ושנים", "לאיל"]) ∧
    (thiefPays 5 2 = 3 ∧ thiefPays 4 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SumkhosSlaughterAdmission

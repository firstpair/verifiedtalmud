import VerifiedTalmud.Catalog
/-! 141b:13–14. The first flag marks that the mother bird was sent away, the second Rava’s nets. After it was sent away Rava surrounded it with nets and caught it; before that he could not. The first flag marks pigeons of a dovecote or attic, the second the rabbinic rule for the ways of peace. They are subject to sending the mother away, and taking them is forbidden as robbery only for the ways of peace. -/
namespace Talmud.RavaCaughtTheReleasedBird
open Catalog

def paragraph13 : List String := ["שלחה", "ואהדר", "לה", "רבא", "פרסתקי", "ותפסה", "וליחוש", "לחשדא", "כלאחר", "יד"]
def paragraph14 : List String := ["ת\"ר", "יוני", "שובך", "ויוני", "עלייה", "חייבות", "בשלוח", "ואסורות", "משום", "גזל", "מפני", "דרכי", "שלום"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayCatch (sentAway nets : Bool) : Bool := sentAway && nets
abbrev robberyForPeace (dovecote ofPeace : Bool) : Bool := dovecote && ofPeace

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 5 = ["ואהדר", "לה", "רבא", "פרסתקי", "ותפסה"]) ∧
    (mayCatch true n = n ∧ mayCatch false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 6 = ["ואסורות", "משום", "גזל", "מפני", "דרכי", "שלום"]) ∧
    (robberyForPeace true p = p ∧ robberyForPeace false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavaCaughtTheReleasedBird

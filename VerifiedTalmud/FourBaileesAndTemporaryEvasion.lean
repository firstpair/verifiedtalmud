import VerifiedTalmud.Catalog
/-! 5b:13–14. Rami bar Ḥama lists four bailees: the unpaid bailee, the borrower, the paid bailee and the renter. The flags mark that he denied part of the deposit and that he is only evading for a while (hoping to find the thief or the animal). A bailee who denies part is not presumed a robber, since he may be evading temporarily. -/
namespace Talmud.FourBaileesAndTemporaryEvasion
open Catalog

def paragraph13 : List String := ["אלא", "הא", "דתני", "רמי", "בר", "חמא", "ארבעה", "שומרין", "צריכין", "כפירה", "במקצת", "והודאה", "במקצת", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר", "נימא", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]
def paragraph14 : List String := ["התם", "נמי", "אשתמוטי", "קא", "משתמיט", "סבר", "משכחנא", "לגנב", "ותפיסנא", "ליה", "א\"נ", "משכחנא", "ליה", "באגם", "ומייתינא", "ליה"]

def words : List String := paragraph13 ++ paragraph14
abbrev bailees : Nat := 4
abbrev mayStillSwear (deniedPart evading : Bool) : Bool := !deniedPart || evading

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 3).take 1 = ["רמי"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 6).take 7 = ["ארבעה", "שומרין", "צריכין", "כפירה", "במקצת", "והודאה", "במקצת"]) ∧
    (bailees = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 25).take 5 = ["התם", "נמי", "אשתמוטי", "קא", "משתמיט"]) ∧
    (mayStillSwear true true = true ∧ mayStillSwear false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FourBaileesAndTemporaryEvasion

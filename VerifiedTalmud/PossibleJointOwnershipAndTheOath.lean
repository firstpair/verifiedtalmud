import VerifiedTalmud.Catalog
/-! 3a:5. The deposit certainly belongs to just one party. The option records the named endpoint for deferral, the arrival of Elijah. The Rabbis allow division on oath. Assuming both oaths and an even sum of two equal units, the two shares exhaust it. -/
namespace Talmud.PossibleJointOwnershipAndTheOath
open Catalog

def words : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "רבנן", "התם", "דודאי", "האי", "מנה", "דחד", "מינייהו", "הוא", "אמרי", "רבנן", "יהא", "מונח", "עד", "שיבא", "אליהו", "הכא", "דאיכא", "למימר", "דתרוייהו", "הוא", "אמרי", "רבנן", "פלגי", "בשבועה"]

abbrev resolution (mayBeJoint : Bool) : Option Person := if mayBeJoint then none else some «elijah»
abbrev eachShare (half : Nat) := (half,half)

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 19).take 1 = ["אליהו"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     (words.drop 7).take 6 = ["דודאי", "האי", "מנה", "דחד", "מינייהו", "הוא"] ∧
     (words.drop 15).take 5 = ["יהא", "מונח", "עד", "שיבא", "אליהו"]) ∧
    (resolution false = some «elijah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «elijah» = true ∧
     (words.drop 21).take 4 = ["דאיכא", "למימר", "דתרוייהו", "הוא"] ∧
     (words.drop 27).take 2 = ["פלגי", "בשבועה"]) ∧
    (resolution true = none ∧ (eachShare n).1 + (eachShare n).2 = 2*n) := by
  refine ⟨by decide, ?_⟩
  constructor; rfl; unfold eachShare; simp; omega

end Talmud.PossibleJointOwnershipAndTheOath

import VerifiedTalmud.Catalog
/-! 21b:6. The first flag marks a purchase from a Jew, the second that the seller did not mention an earlier birth. Its offspring is a definite firstborn. The flags are as before. Had it given birth before, the seller would have boasted of it; his silence shows it had not. -/
namespace Talmud.BoughtFromAJewAndTheFirstborn
open Catalog

def words : List String := ["מצינו", "לוקח", "מעובד", "כוכבים", "לוקח", "מישראל", "מאי", "אמר", "רב", "בכור", "ודאי", "דאם", "איתא", "דבכרה", "אישתבוחי", "הוה", "מישתבח", "ליה"]

abbrev definiteFirstborn (boughtFromJew sellerSilent : Bool) : Bool := boughtFromJew && sellerSilent

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["מאי", "אמר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 9).take 2 = ["בכור", "ודאי"]) ∧
    (definiteFirstborn true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 14).take 4 = ["אישתבוחי", "הוה", "מישתבח", "ליה"]) ∧
    (definiteFirstborn j false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BoughtFromAJewAndTheFirstborn

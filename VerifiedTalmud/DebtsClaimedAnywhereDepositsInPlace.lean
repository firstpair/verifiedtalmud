import VerifiedTalmud.Catalog
/-! 118a:3–4. The flags mark a loan and a claim made in the item’s own kind of place. A loan may be claimed anywhere; a lost item and a deposit only in their place. The flags mark the depositor going out to the wilderness and the bailee saying he goes there too. The mishna’s stipulation is needed for that case: having said so, he may return it there. -/
namespace Talmud.DebtsClaimedAnywhereDepositsInPlace
open Catalog

def paragraph3 : List String := ["גמ׳", "ורמינהו", "מלוה", "משתלמת", "בכל", "מקום", "אבידה", "ופקדון", "אין", "משתלמין", "אלא", "במקומן", "אמר", "אביי", "ה\"ק", "מלוה", "ניתנה", "ליתבע", "בכל", "מקום", "אבידה", "ופקדון", "לא", "ניתנו", "ליתבע", "אלא", "במקומן:"]
def paragraph4 : List String := ["על", "מנת", "לצאת", "במדבר:", "פשיטא", "לא", "צריכא", "דא\"ל", "ליהוי", "האי", "פקדון", "גבך", "דאנא", "למדבר", "נפיקנא", "וא\"ל", "איהו", "אנא", "למדבר", "נמי", "בעינא", "למיפק", "אי", "בעינא", "לאהדרינהו", "לך", "התם", "מהדרנא", "לך:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayClaim (loan inItsPlace : Bool) := loan || inItsPlace
abbrev returnInDesert (depositorGoes bailedGoes : Bool) := depositorGoes && bailedGoes

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 5 = ["מלוה", "ניתנה", "ליתבע", "בכל", "מקום"]) ∧
    (mayClaim true p = true ∧ mayClaim false true = true ∧ mayClaim false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 44).take 5 = ["אנא", "למדבר", "נמי", "בעינא", "למיפק"]) ∧
    (returnInDesert true true = true ∧ returnInDesert d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DebtsClaimedAnywhereDepositsInPlace

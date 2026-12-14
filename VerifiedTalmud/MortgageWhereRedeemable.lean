import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67a:12–14. The amount still owed is the loan less the produce he has consumed; he is removed when nothing is owed. Mar, son of Rav Yosef, reports this in Rava’s name for a place where the debtor may redeem. The excess is recovered only when the land belongs to orphans. -/
namespace Talmud.MortgageWhereRedeemable
open Catalog

def paragraph12 : List String := ["אמר", "מר", "בריה", "דרב", "יוסף", "משמיה", "דרבא", "הא", "משכנתא", "באתרא", "דמסלקי", "אכל", "שיעור", "זוזי", "מסלקינן", "ליה"]
def paragraph13 : List String := ["אכל", "טפי", "לא", "מפקינן", "מיניה", "ולא", "מחשבינן", "משטרא", "לשטרא"]
def paragraph14 : List String := ["ובדיתמי", "אכל", "שיעור", "זוזי", "מסלקינן", "ליה", "אכל", "טפי", "מפקינן", "מיניה", "ומחשבינן", "משטרא", "לשטרא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev stillOwed (eaten loan : Nat) : Nat := loan - eaten
abbrev ordinaryRefund (_eaten _loan : Nat) : Nat := 0
abbrev orphanRefund (eaten loan : Nat) : Nat := eaten - loan

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-yosef» then decide ((words.drop 1).take 4 = ["מר", "בריה", "דרב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 6).take 1 = ["דרבא"]) else
  false

theorem textualCase (eaten loan : Nat) :
    (inPassage «mar-b-rav-yosef» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["אכל", "שיעור", "זוזי", "מסלקינן", "ליה"]) ∧
    (loan ≤ eaten → stillOwed eaten loan = 0) := by
  refine ⟨by decide, ?_⟩
  unfold stillOwed
  omega

theorem consequence (eaten loan : Nat) :
    (inPassage «mar-b-rav-yosef» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 5 = ["אכל", "טפי", "לא", "מפקינן", "מיניה"] ∧
     (words.drop 25).take 10 = ["ובדיתמי", "אכל", "שיעור", "זוזי", "מסלקינן", "ליה", "אכל", "טפי", "מפקינן", "מיניה"]) ∧
    (loan < eaten → ordinaryRefund eaten loan = 0 ∧ 0 < orphanRefund eaten loan) := by
  refine ⟨by decide, ?_⟩
  unfold ordinaryRefund orphanRefund
  omega

end Talmud.MortgageWhereRedeemable

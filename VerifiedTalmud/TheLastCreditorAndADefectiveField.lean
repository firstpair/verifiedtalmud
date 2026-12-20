import VerifiedTalmud.Catalog
import VerifiedTalmud.SuccessiveContractsAndPriority
/-! 93b:12. Shmuel introduces the interpretation developed on the next page. Aggregate three equal senior claims and let one of four equal fields fail. If the last collection stands, it absorbs a full share that reversal would have left for the earlier creditors. If the four equal shares remain fully funded the two rules for a late creditor leave the same amount to the fourth wife. This isolates the disputed risk behind the oath requirement. -/
namespace Talmud.TheLastCreditorAndADefectiveField
open Catalog

def words : List String := ["גמ׳", "במאי", "קמיפלגי", "אמר", "שמואל"]
def context93bp10 : List String := ["מתני׳", "מי", "שהיה", "נשוי", "ד'", "נשים", "ומת", "הראשונה", "קודמת", "לשניה", "ושניה", "לשלישית", "ושלישית", "לרביעית", "וראשונה", "נשבעת", "לשניה", "ושניה", "לשלישית", "ושלישית", "לרביעית", "והרביעית", "נפרעת", "שלא", "בשבועה", "בן", "ננס", "אומר", "וכי", "מפני", "שהיא", "אחרונה", "נשכרת", "אף", "היא", "לא", "תפרע", "אלא", "בשבועה"]
def context94ap1 : List String := ["כגון", "שנמצאת", "אחת", "מהן", "שדה", "שאינה", "שלו", "ובבעל", "חוב", "מאוחר", "שקדם", "וגבה", "קמיפלגי"]
def context94ap2 : List String := ["ת\"ק", "סבר", "מה", "שגבה", "לא", "גבה"]
def context94ap3 : List String := ["ובן", "ננס", "סבר", "מה", "שגבה", "גבה"]


open SuccessiveContractsAndPriority
def estate (nominal loss : Nat) := nominal - loss

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((context93bp10.drop 25).take 3 = ["בן", "ננס", "אומר"]) else
  false

theorem whyLast (c : Nat) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context94ap1.drop 1).take 6 = ["שנמצאת", "אחת", "מהן", "שדה", "שאינה", "שלו"] ∧
     (context94ap2.drop 2).take 4 = ["מה", "שגבה", "לא", "גבה"] ∧
     (context94ap3.drop 0).take 6 = ["ובן", "ננס", "סבר", "מה", "שגבה", "גבה"] ∧
     (words.drop 1).take 4 = ["במאי", "קמיפלגי", "אמר", "שמואל"]) ∧
    (kept true (estate (4*c) c) (3*c) c - kept false (estate (4*c) c) (3*c) c = c) := by
  refine ⟨by decide, ?_⟩
  simp [kept, juniorShare, estate] <;> omega

theorem safe (c : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (context93bp10.drop 21).take 4 = ["והרביעית", "נפרעת", "שלא", "בשבועה"] ∧
     (context94ap1.drop 1).take 6 = ["שנמצאת", "אחת", "מהן", "שדה", "שאינה", "שלו"] ∧
     (words.drop 1).take 2 = ["במאי", "קמיפלגי"]) ∧
    (kept true (4*c) (3*c) c = kept false (4*c) (3*c) c) := by
  refine ⟨by decide, ?_⟩
  simp [kept, juniorShare] <;> omega

end Talmud.TheLastCreditorAndADefectiveField

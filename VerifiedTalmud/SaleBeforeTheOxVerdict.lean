import VerifiedTalmud.Catalog
/-! 44b:23. Read the baraita across the folio break. Time starts after the killing. The verdict cuts off the power to sell, so the preceding tick is last when a preceding tick exists. The opening of the baraita and the mishna’s consecration case share a cutoff. An act no later than an effective sale lies on the same side of the verdict. -/
namespace Talmud.SaleBeforeTheOxVerdict
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "שור", "שהמית", "עד", "שלא", "נגמר", "דינו", "מכרו"]
def context45ap1 : List String := ["מכור", "הקדישו", "מוקדש", "שחטו", "בשרו", "מותר", "החזירו", "שומר", "לבית", "בעליו", "מוחזר"]
def context45ap2 : List String := ["משנגמר", "דינו", "מכרו", "אינו", "מכור", "הקדישו", "אינו", "מוקדש", "שחטו", "בשרו", "אסור", "החזירו", "שומר", "לבית", "בעליו", "אינו", "מוחזר", "ר'", "יעקב", "אומר", "אף", "משנגמר", "דינו", "החזירו", "שומר", "לבעליו", "מוחזר"]
def context44bp21 : List String := ["מתני׳", "שור", "שהוא", "יוצא", "ליסקל", "והקדישו", "בעליו", "אינו", "מוקדש", "שחטו", "בשרו", "אסור", "ואם", "עד", "שלא", "נגמר", "דינו", "הקדישו", "בעליו", "מוקדש", "ואם", "שחטו", "בשרו", "מותר"]


def transferable (saleTime verdictTime : Nat) := saleTime < verdictTime

theorem start (t v : Nat) :
    ((context45ap1.drop 0).take 3 = ["מכור", "הקדישו", "מוקדש"] ∧
     (context45ap2.drop 0).take 5 = ["משנגמר", "דינו", "מכרו", "אינו", "מכור"] ∧
     (words.drop 3).take 7 = ["שור", "שהמית", "עד", "שלא", "נגמר", "דינו", "מכרו"]) ∧
    (0 < v → transferable (v-1) v ∧ ¬ transferable v v ∧ (transferable t v → t ≤ v-1)) := by
  refine ⟨by decide, ?_⟩
  unfold transferable
  omega

theorem timing (t sale v : Nat) :
    ((context45ap1.drop 0).take 3 = ["מכור", "הקדישו", "מוקדש"] ∧
     (context44bp21.drop 13).take 7 = ["עד", "שלא", "נגמר", "דינו", "הקדישו", "בעליו", "מוקדש"] ∧
     (words.drop 5).take 5 = ["עד", "שלא", "נגמר", "דינו", "מכרו"]) ∧
    (transferable sale v → t ≤ sale → transferable t v ∧ t < v) := by
  refine ⟨by decide, ?_⟩
  unfold transferable
  omega

end Talmud.SaleBeforeTheOxVerdict

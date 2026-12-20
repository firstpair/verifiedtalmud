import VerifiedTalmud.Catalog
import VerifiedTalmud.TenSaplingsAndThreeTrees
/-! 27a:5. Measure the nearest boundary in whole cubits. Every positive width below sixteen refutes the suggested inference from buying the land together with the tree. Take sixteen cubits in every direction. At that threshold the discussion’s circular approximation gives the same 768 square cubits obtained for three trees. -/
namespace Talmud.LandAcquiredWithOneTree
open Catalog

def words : List String := ["תא", "שמע", "הקונה", "אילן", "וקרקעו", "מביא", "וקורא", "מאי", "לאו", "כל", "שהוא", "לא", "י\"ו", "אמה"]
def context26bp8 : List String := ["אמר", "עולא", "אילן", "הסמוך", "למצר", "בתוך", "שש", "עשרה", "אמה", "גזלן", "הוא", "ואין", "מביאין", "ממנו", "בכורים"]
def context27ap4 : List String := ["מכדי", "כמה", "מרובע", "יותר", "על", "העיגול", "רביע", "פשו", "להו", "ז'", "מאה", "ושתין", "ותמניא", "אכתי", "פש", "ליה", "פלגא", "דאמתא", "היינו", "דלא", "דק", "ולחומרא", "לא", "דק"]


def sufficient (border : Nat) := 16 ≤ border

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context26bp8.drop 0).take 2 = ["אמר", "עולא"]) else
  false

theorem proposedReading (w : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 9 = ["הקונה", "אילן", "וקרקעו", "מביא", "וקורא", "מאי", "לאו", "כל", "שהוא"]) ∧
    (0 < w → w < 16 → ¬ sufficient w) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

theorem answer :
    (inPassage «ulla» = true ∧
     (context27ap4.drop 10).take 3 = ["מאה", "ושתין", "ותמניא"] ∧
     (words.drop 11).take 3 = ["לא", "י\"ו", "אמה"]) ∧
    (sufficient 16 ∧ TenSaplingsAndThreeTrees.roundEstimate 16 = 768) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  decide

end Talmud.LandAcquiredWithOneTree

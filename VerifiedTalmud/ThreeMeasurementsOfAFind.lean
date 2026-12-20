import VerifiedTalmud.Catalog
/-! 28a:8. Represent Rava’s adjacent preferences among these three reports by ranks. The combined measurement gives only the sum of the two dimensions. Derive the third comparison by transitivity of the ranking. Within the three-report model, one side strictly outranks the other exactly when the ranks differ. Hold witness evidence and all other distinguishing features absent. -/
namespace Talmud.ThreeMeasurementsOfAFind
open Catalog

def words : List String := ["מדת", "ארכו", "ומדת", "רחבו", "ומדת", "משקלותיו", "ינתן", "למדת", "משקלותיו"]
def context28ap3 : List String := ["אמר", "רבא", "אם", "תמצי", "לומר", "סימנין", "דאורייתא", "אם", "תמצי", "לומר", "הא", "פשיט", "ליה", "סימנין", "דאורייתא", "משום", "דאיכא", "למימר", "כדשנינן"]
def context28ap7 : List String := ["מדת", "ארכו", "ומדת", "רחבו", "ומדת", "גמיו", "ינתן", "למדת", "ארכו", "ורחבו"]
def context28ap4 : List String := ["סימנין", "וסימנין", "יניח", "סימנין", "ועדים", "ינתן", "לבעל", "העדים", "סימנין", "וסימנין", "ועד", "אחד", "עד", "אחד", "כמאן", "דליתיה", "דמי", "ויניח"]


inductive Measure where
  | combined | dimensions | weight
  deriving DecidableEq
def rank : Measure → Nat
  | .combined => 0
  | .dimensions => 1
  | .weight => 2
def prefer (a b : Measure) := rank b < rank a

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context28ap3.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem order :
    (inPassage «rava» = true ∧
     (context28ap7.drop 6).take 4 = ["ינתן", "למדת", "ארכו", "ורחבו"] ∧
     (words.drop 0).take 9 = ["מדת", "ארכו", "ומדת", "רחבו", "ומדת", "משקלותיו", "ינתן", "למדת", "משקלותיו"]) ∧
    (prefer .dimensions .combined ∧ prefer .weight .dimensions ∧ prefer .weight .combined) := by
  refine ⟨by decide, ?_⟩
  simp [prefer, rank]

theorem tie (a b : Measure) :
    (inPassage «rava» = true ∧
     (context28ap4.drop 0).take 3 = ["סימנין", "וסימנין", "יניח"] ∧
     (words.drop 6).take 3 = ["ינתן", "למדת", "משקלותיו"]) ∧
    ((¬ prefer a b ∧ ¬ prefer b a) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> simp [prefer, rank]

end Talmud.ThreeMeasurementsOfAFind

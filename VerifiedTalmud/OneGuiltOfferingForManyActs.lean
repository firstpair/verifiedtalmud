import VerifiedTalmud.Catalog
/-! 9a:27–28. The number counts the acts. However many there are, he brings one guilt offering. The flags mark the maidservant case and a deliberate act. The verse speaks of a deliberate act, so the extra phrase makes the unwitting act like it: both bring the offering. -/
namespace Talmud.OneGuiltOfferingForManyActs
open Catalog

def paragraph27 : List String := ["דת\"ר", "וכפר", "עליו", "הכהן", "באיל", "האשם", "על", "חטאתו", "אשר", "חטא", "מלמד", "שמביא", "קרבן", "אחד", "על", "עבירות", "הרבה", "(באיל", "האשם)", "ונסלח", "לו", "מחטאתו", "אשר", "חטא", "לעשות", "מזיד", "כשוגג"]
def paragraph28 : List String := ["והא", "קרא", "כי", "כתיב", "במזיד", "כתיב", "אלא", "אימא", "לעשות", "שוגג", "כמזיד"]

def words : List String := paragraph27 ++ paragraph28
abbrev offerings (acts : Nat) : Nat := if acts = 0 then 0 else 1
abbrev brings (maidservant deliberate : Bool) : Bool := maidservant || !deliberate

theorem textualCase (n : Nat) :
    ((words.drop 10).take 7 = ["מלמד", "שמביא", "קרבן", "אחד", "על", "עבירות", "הרבה"]) ∧
    (offerings (n + 1) = 1 ∧ offerings 0 = 0) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

theorem consequence (d : Bool) :
    ((words.drop 33).take 5 = ["אלא", "אימא", "לעשות", "שוגג", "כמזיד"]) ∧
    (brings true d = true ∧ brings false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OneGuiltOfferingForManyActs

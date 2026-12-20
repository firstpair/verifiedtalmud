import VerifiedTalmud.Catalog
/-! 11a:14. Ameimar treats a pit used from all sides as having four cubits of access in every direction. Measure depth and do not add corner areas. Under the continuation on 11b, access remains in front of the entrance alone. Other sides lose that particular allowance. -/
namespace Talmud.AccessToTheFeedPit
open Catalog

def words : List String := ["אמר", "אמימר", "האי", "פירא", "דסופלי", "יש", "לו", "ארבע", "אמות", "לכל", "רוח", "ורוח", "ולא", "אמרן", "אלא", "דלא", "מייחד", "ליה", "פתחא"]
def context11bp1 : List String := ["אבל", "מייחד", "ליה", "פיתחא", "אין", "לו", "אלא", "ארבע", "אמות", "לפני", "פתחו"]


def depth (assigned atEntrance : Bool) : Nat := if !assigned || atEntrance then 4 else 0

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 2 = ["אמר", "אמימר"]) else
  false

theorem allSides (entrance : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 2).take 10 = ["האי", "פירא", "דסופלי", "יש", "לו", "ארבע", "אמות", "לכל", "רוח", "ורוח"]) ∧
    (depth false entrance = 4) := by
  refine ⟨by decide, ?_⟩
  cases entrance <;> decide

theorem oneEntrance (entrance : Bool) :
    (inPassage «amemar» = true ∧
     (context11bp1.drop 4).take 7 = ["אין", "לו", "אלא", "ארבע", "אמות", "לפני", "פתחו"] ∧
     (words.drop 15).take 4 = ["דלא", "מייחד", "ליה", "פתחא"]) ∧
    (depth true entrance ≠ depth false entrance ↔ entrance = false) := by
  refine ⟨by decide, ?_⟩
  cases entrance <;> decide

end Talmud.AccessToTheFeedPit

import VerifiedTalmud.Catalog
/-! 64b:1. The baraita supporting Rav Pappa at 64a:14–15 ends with the return of the established twentieth day and release of the thirtieth. Consider only these two dates. Compare the two endpoints of this example. The flags indicate active concerns rather than observations on an individual day. -/
namespace Talmud.ReturnToTheTwentiethDay
open Catalog

def words : List String := ["ונאסר", "יום", "עשרים", "מפני", "שאורח", "בזמנו", "בא"]

def context64ap14 : List String := ["תניא", "כותיה", "דרב", "פפא", "היתה", "למודה", "להיות", "רואה", "יום", "עשרים", "ושינתה", "ליום", "שלשים", "זה", "וזה", "אסורין", "הגיע", "יום", "עשרים", "ולא", "ראתה", "מותרת", "לשמש", "עד", "יום", "שלשים", "וחוששת", "ליום", "שלשים"]
abbrev restricted2077 (day : Nat) (usual shifted : Bool) := (day = 20 ∧ usual = true) ∨ (day = 30 ∧ shifted = true)
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context64ap14.drop 2).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 7 = ["ונאסר", "יום", "עשרים", "מפני", "שאורח", "בזמנו", "בא"]) ∧
    (restricted2077 d true false ↔ d = 20) := by
  refine ⟨by decide, ?_⟩
  simp [restricted2077]

theorem consequence (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["ונאסר", "יום", "עשרים"]) ∧
    (restricted2077 d true true ∧ ¬ restricted2077 d true false ↔ d = 30) := by
  refine ⟨by decide, ?_⟩
  unfold restricted2077
  simp
  omega

end Talmud.ReturnToTheTwentiethDay

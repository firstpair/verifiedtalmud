import VerifiedTalmud.Catalog
/-! 75b:1–2. Measure equal portions in common units. Test only presence of fit water under the initial argument. Eliezer is the interlocutor in the first answer. The inference requires both personal endorsement and a shared rule. -/
namespace Talmud.HalfFitWaterAndTheAlternativeDistinction
open Catalog

def paragraph1 : List String := ["הזאה", "כל", "שהוא", "מטהרת", "הזאה", "אינה", "צריכה", "שיעור", "הזאה", "מחצה", "כשר", "ומחצה", "פסול"]
def paragraph2 : List String := ["לדבריו", "דר\"א", "קאמר", "ואיבעית", "אימא", "הזאה", "לחוד", "ונתינה", "לחוד:"]

def words : List String := paragraph1 ++ paragraph2
abbrev sufficient (fit : Nat) := 0 < fit
abbrev transfer (own shared : Bool) := own && shared
abbrev interlocutor := «rabbi-eliezer-b-hyrcanus»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 1 = ["דר\"א"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 13 = ["הזאה", "כל", "שהוא", "מטהרת", "הזאה", "אינה", "צריכה", "שיעור", "הזאה", "מחצה", "כשר", "ומחצה", "פסול"]) ∧
    (sufficient n ↔ 0 < n+n) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

theorem consequence (o s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 9 = ["לדבריו", "דר\"א", "קאמר", "ואיבעית", "אימא", "הזאה", "לחוד", "ונתינה", "לחוד:"]) ∧
    (interlocutor = «rabbi-eliezer-b-hyrcanus» ∧ (transfer o s = false ↔ o = false ∨ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.HalfFitWaterAndTheAlternativeDistinction

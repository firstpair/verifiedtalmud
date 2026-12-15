import VerifiedTalmud.Catalog
/-! 17b:1–2. Restrict the terminology to the two counts named in the answer. The next paragraph challenges the application of this distinction. Disjoint terminology alone does not settle the subsequent objection about the different rulings. -/
namespace Talmud.TheTwoTermsInEliezersDistinction
open Catalog

def paragraph1 : List String := ["סכין", "שיש", "בה", "פגימות", "הרבה", "תידון", "כמגירה", "ושאין", "בה", "אלא", "פגימה", "אחת", "אוגרת", "פסולה", "מסוכסכת", "כשרה", "היכי", "דמיא", "אוגרת", "היכי", "דמיא", "מסוכסכת", "א\"ר", "אליעזר", "אוגרת", "משתי", "רוחות", "מסוכסכת", "מרוח", "אחת"]
def paragraph2 : List String := ["מאי", "שנא", "משתי", "רוחות", "דמורשא", "קמא", "מחליש", "ומורשא", "בתרא", "בזע", "מרוח", "אחת", "נמי", "חורפא", "דסכינא", "מחליש", "מורשא", "בזע", "דקאים", "ארישא", "דסכינא", "סוף", "סוף", "כי", "אזלא", "מחלשא", "כי", "אתא", "בזע", "כגון", "שהוליך", "ולא", "הביא"]

def words : List String := paragraph1 ++ paragraph2
abbrev catches79 (sides : Nat) := sides = 2
abbrev entangles79 (sides : Nat) := sides = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 1 = ["אליעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 6 = ["היכי", "דמיא", "אוגרת", "היכי", "דמיא", "מסוכסכת"] ∧
     (words.drop 23).take 7 = ["אליעזר", "אוגרת", "משתי", "רוחות", "מסוכסכת", "מרוח", "אחת"]) ∧
    (1 ≤ n → n ≤ 2 → (catches79 n ↔ ¬ entangles79 n)) := by
  refine ⟨by decide, ?_⟩
  unfold catches79 entangles79
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 6 = ["אוגרת", "משתי", "רוחות", "מסוכסכת", "מרוח", "אחת"] ∧
     (words.drop 30).take 4 = ["מאי", "שנא", "משתי", "רוחות"]) ∧
    (¬ (catches79 n ∧ entangles79 n)) := by
  refine ⟨by decide, ?_⟩
  unfold catches79 entangles79
  omega

end Talmud.TheTwoTermsInEliezersDistinction

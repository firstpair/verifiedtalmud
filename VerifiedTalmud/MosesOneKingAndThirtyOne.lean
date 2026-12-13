import VerifiedTalmud.Catalog
/-! 32a:28. In Rabbi Elazar’s account Moses anticipates what the nations might say. The hypothetical numerical capacity compatible with success against one and failure against thirty-one has thirty positive integer values. For any hypothetical bound compatible with that objection, a further observation requiring thirty-one lies beyond it. The bound models the observers’ reasoning only. -/
namespace Talmud.MosesOneKingAndThirtyOne
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "אמר", "משה", "לפני", "הקב\"ה", "רבש\"ע", "עכשיו", "יאמרו", "אומות", "העולם", "תשש", "כחו", "כנקבה", "ואינו", "יכול", "להציל", "אמר", "הקב\"ה", "למשה", "והלא", "כבר", "ראו", "נסים", "וגבורות", "שעשיתי", "להם", "על", "הים", "אמר", "לפניו", "רבונו", "של", "עולם", "עדיין", "יש", "להם", "לומר", "למלך", "אחד", "יכול", "לעמוד", "לשלשים", "ואחד", "מלכים", "אינו", "יכול", "לעמוד"]

def countermodel (limit : Nat) := 1 ≤ limit ∧ ¬ 31 ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «moses» then decide ((words.drop 4).take 1 = ["משה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «moses» = true ∧
     (words.drop 39).take 10 = ["למלך", "אחד", "יכול", "לעמוד", "לשלשים", "ואחד", "מלכים", "אינו", "יכול", "לעמוד"]) ∧
    (countermodel n ↔ 1 ≤ n ∧ n ≤ 30) := by
  refine ⟨by decide, ?_⟩
  unfold countermodel
  omega

theorem consequence (n k : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «moses» = true ∧
     (words.drop 21).take 9 = ["והלא", "כבר", "ראו", "נסים", "וגבורות", "שעשיתי", "להם", "על", "הים"] ∧
     (words.drop 35).take 14 = ["עדיין", "יש", "להם", "לומר", "למלך", "אחד", "יכול", "לעמוד", "לשלשים", "ואחד", "מלכים", "אינו", "יכול", "לעמוד"]) ∧
    (countermodel n → k ≥ 31 → n < k) := by
  refine ⟨by decide, ?_⟩
  unfold countermodel
  omega

end Talmud.MosesOneKingAndThirtyOne

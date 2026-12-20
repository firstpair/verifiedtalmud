import VerifiedTalmud.Catalog
/-! 47a:5, 47a:11. In the discussion of obtaining a coffin and shrouds, require the degrading feature of the example in addition to delay. The identity of the person honored is not decisive for that comparison. Illustrate the received two-ground partition by grouping four consecutive ranks in pairs, numbered from zero. It preserves the boundary between the two pairs without giving each grade a separate ground. -/
namespace Talmud.OvernightHonorAndTwoBurialGrounds
open Catalog

def paragraph5 : List String := ["ומשום", "כבודו", "של", "חי", "מבית", "ליה", "למת", "אין", "כי", "אמר", "רחמנא", "(דברים", "כא,", "כג)", "לא", "תלין", "נבלתו", "על", "העץ", "דומיא", "דתלוי", "דאית", "ביה", "בזיון", "אבל", "הכא", "כיון", "דלית", "ביה", "בזיון", "לא"]
def paragraph11 : List String := ["וכשם", "שאין", "קוברין", "רשע", "אצל", "צדיק", "כך", "אין", "קוברין", "רשע", "חמור", "אצל", "רשע", "קל", "וליתקון", "ארבע", "קברות", "שני", "קברות", "גמרא", "גמירי", "לה"]
def context47ap4 : List String := ["ת\"ש", "הלינו", "לכבודו", "להביא", "לו", "ארון", "ותכריכין", "אינו", "עובר", "עליו", "מאי", "לאו", "לכבודו", "של", "מת", "לא", "לכבודו", "של", "חי"]
def words : List String := paragraph5 ++ paragraph11

def violates (overnight degrading : Bool) := overnight && degrading
def ground (rank : Nat) := rank / 2

theorem limitingFeature (o d : Bool) :
    ((context47ap4.drop 1).take 6 = ["הלינו", "לכבודו", "להביא", "לו", "ארון", "ותכריכין"] ∧
     (words.drop 19).take 5 = ["דומיא", "דתלוי", "דאית", "ביה", "בזיון"] ∧
     (words.drop 26).take 5 = ["כיון", "דלית", "ביה", "בזיון", "לא"]) ∧
    (violates o d ≠ o ↔ o = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem twoNotFour (i j : Nat) :
    ((words.drop 45).take 8 = ["וליתקון", "ארבע", "קברות", "שני", "קברות", "גמרא", "גמירי", "לה"]) ∧
    (i < 4 → j < 4 → (ground i = ground j ↔ (i < 2 ↔ j < 2))) := by
  refine ⟨by decide, ?_⟩
  unfold ground
  omega

end Talmud.OvernightHonorAndTwoBurialGrounds

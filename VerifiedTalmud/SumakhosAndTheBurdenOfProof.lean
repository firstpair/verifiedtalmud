import VerifiedTalmud.Catalog
/-! 46a:9–10. Payment is counted in halves of the claim. Without proof Sumakhos divides, so the claimant receives half; with proof he receives all of it. Even when the injured party is certain and the defendant unsure, the claimant must bring proof, so on the Rabbis’ view an unproved claim yields nothing whatever the certainty. -/
namespace Talmud.SumakhosAndTheBurdenOfProof
open Catalog

def paragraph9 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "זו", "דברי", "סומכוס", "דאמר", "ממון", "המוטל", "בספק", "חולקין", "אבל", "חכמים", "אומרים", "זה", "כלל", "גדול", "בדין", "המוציא", "מחבירו", "עליו", "הראיה"]
def paragraph10 : List String := ["למה", "לי", "למימר", "זה", "כלל", "גדול", "בדין", "אצטריך", "דאפילו", "ניזק", "אומר", "ברי", "ומזיק", "אומר", "שמא", "המוציא", "מחבירו", "עליו", "הראיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev paidHalves (sumkhos proved certainClaim : Bool) : Nat := if proved then 2 else if sumkhos then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «sumkhos» then decide ((words.drop 8).take 1 = ["סומכוס"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 10).take 4 = ["ממון", "המוטל", "בספק", "חולקין"]) ∧
    (paidHalves true false c = 1 ∧ paidHalves s true c = 2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 34).take 6 = ["ניזק", "אומר", "ברי", "ומזיק", "אומר", "שמא"]) ∧
    (paidHalves false false c = 0) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SumakhosAndTheBurdenOfProof

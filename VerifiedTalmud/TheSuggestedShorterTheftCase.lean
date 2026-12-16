import VerifiedTalmud.Catalog
/-! 75a:19. The question proposes a case with only principal payable, on the evidence or admission described. The same total with no fine is compatible with either source of the principal obligation. The next page explores why that distinction matters. -/
namespace Talmud.TheSuggestedShorterTheftCase
open Catalog

def words : List String := ["למה", "לי", "דתני", "גנב", "על", "פי", "שנים", "ליתני", "גנב", "וטבח", "[ומכר]", "על", "פי", "עד", "אחד", "או", "על", "פי", "עצמו", "אינו", "משלם", "אלא", "הקרן"]

abbrev payment543 (principal fine : Nat) := principal + fine
abbrev route543 (witnesses : Bool) (p : Nat) := (if witnesses then "prior proof" else "admission", payment543 p 0)

theorem textualCase (p : Nat) :
    ((words.drop 7).take 16 = ["ליתני", "גנב", "וטבח", "[ומכר]", "על", "פי", "עד", "אחד", "או", "על", "פי", "עצמו", "אינו", "משלם", "אלא", "הקרן"]) ∧
    (payment543 p 0 = p) := by
  refine ⟨by decide, ?_⟩
  unfold payment543
  omega

theorem consequence (p : Nat) :
    ((words.drop 0).take 7 = ["למה", "לי", "דתני", "גנב", "על", "פי", "שנים"]) ∧
    ((route543 true p).2 = (route543 false p).2 ∧ (route543 true p).1 ≠ (route543 false p).1) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.TheSuggestedShorterTheftCase

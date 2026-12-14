import VerifiedTalmud.Catalog
/-! 2a:7–8. The flags say the offering was slaughtered and its blood sprinkled for its own sake. Without the right intent at slaughter it does not count for the owner, though it remains sacred. The first flag says the offering keeps its sanctity; the second that the slaughter already deviated. Rava rules that a burnt offering slaughtered not for its sake still may not have its blood sprinkled not for its sake. -/
namespace Talmud.BurntOfferingKeepsItsSanctity
open Catalog

def paragraph7 : List String := ["הא", "קמ\"ל", "לבעלים", "הוא", "דלא", "עלו", "לשם", "חובה", "אבל", "בקדושתייהו", "קיימי", "ואסור", "לשנויי", "בהו"]
def paragraph8 : List String := ["וכדרבא", "דאמר", "רבא", "עולה", "ששחטה", "שלא", "לשמה", "אסור", "לזרוק", "דמה", "שלא", "לשמה"]

def words : List String := paragraph7 ++ paragraph8
abbrev ownerCredited (slaughteredForSake sprinkledForSake : Bool) : Bool := slaughteredForSake && sprinkledForSake
abbrev maySprinkleForOtherSake (stillSacred alreadyDeviated : Bool) : Bool := !stillSacred && alreadyDeviated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 3 = ["דאמר", "רבא", "עולה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["לבעלים", "הוא", "דלא", "עלו", "לשם", "חובה"]) ∧
    (ownerCredited false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["אסור", "לזרוק", "דמה", "שלא", "לשמה"]) ∧
    (maySprinkleForOtherSake true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BurntOfferingKeepsItsSanctity

import VerifiedTalmud.Catalog
/-! 125a:6. The property was given to the donor’s grandmother before his heirs. On the stated premise that her sale is effective she can exhaust the entire remainder while the daughter is alive. The Western reply reaches Rav Anan’s result for the husband on a different ground. Allow successors as in Rav Huna’s broad reading, then exclude the husband from unrealized property. Compare the hypothetical son. -/
namespace Talmud.TheRemainderAfterTheGrandmother
open Catalog

def words : List String := ["מאי", "סבתא", "דההוא", "דאמר", "להו"]
def context125ap2 : List String := ["ועוד", "(הא", "את", "הוא", "דאמרת)", "מסתבר", "טעמא", "דבני", "מערבא", "דאי", "קדים", "סבתא", "וזבנא", "זבינה", "זביני"]
def context125bp1 : List String := ["נכסי", "לסבתא", "ובתרה", "לירתאי", "הויא", "ליה", "ברתא", "דהוה", "נסיבא", "שכיבא", "בחיי", "בעלה", "ובחיי", "סבתא", "בתר", "דשכיבא", "סבתא", "אתא", "בעל", "קא", "תבע"]
def context125bp2 : List String := ["אמר", "רב", "הונא", "לירתי", "ואפי'", "לירתי", "ירתי", "ורב", "ענן", "אמר", "לירתי", "ולא", "לירתי", "ירתי"]
def context125bp3 : List String := ["שלחו", "מתם", "הלכתא", "כוותיה", "דרב", "ענן", "ולאו", "מטעמיה", "הלכת'", "כוותיה", "דרב", "ענן", "דבעל", "לא", "ירית", "ולאו", "מטעמיה", "דאילו", "רב", "ענן", "סבר", "אע\"ג", "דהוה", "לי'", "ברא", "לברתיה", "לא", "ירית", "ולא", "היא", "דאילו", "הוה", "ליה", "ברא", "לברתיה", "ודאי", "ירית", "ובעל", "היינו", "טעמא", "דלא", "ירית", "משום", "דהוה", "ליה", "ראוי", "ואין", "הבעל", "נוטל", "בראוי", "כבמוחזק"]


def available (estate sold : Nat) := estate - sold
def throughDaughter (broad son held : Bool) := broad && (son || held)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context125bp2.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-anan» then decide ((context125bp2.drop 7).take 3 = ["ורב", "ענן", "אמר"]) else
  false

theorem residue (estate sold : Nat) :
    ((context125ap2.drop 9).take 6 = ["דאי", "קדים", "סבתא", "וזבנא", "זבינה", "זביני"] ∧
     (context125bp1.drop 0).take 4 = ["נכסי", "לסבתא", "ובתרה", "לירתאי"] ∧
     (words.drop 0).take 2 = ["מאי", "סבתא"]) ∧
    (sold ≤ estate → available estate sold + sold = estate ∧ available estate estate = 0) := by
  refine ⟨by decide, ?_⟩
  unfold available
  omega

theorem claimant (child : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-anan» = true ∧
     (context125bp1.drop 0).take 4 = ["נכסי", "לסבתא", "ובתרה", "לירתאי"] ∧
     (context125bp3.drop 46).take 5 = ["ואין", "הבעל", "נוטל", "בראוי", "כבמוחזק"] ∧
     (words.drop 2).take 3 = ["דההוא", "דאמר", "להו"]) ∧
    ((throughDaughter true child false = true ↔ child = true) ∧ throughDaughter false child false = false) := by
  refine ⟨by decide, ?_⟩
  cases child <;> decide

end Talmud.TheRemainderAfterTheGrandmother

import VerifiedTalmud.Catalog
/-! 95b:1–3. Read Rav Yeimar’s challenge to Rav Ashi in units of years of use. The drying halfway through leaves five unprovided years. The reply distinguishes a hazard foreseeable to purchasers. Assume a valid prior claim and property subject to it. In the final ruling blight of the free assets allows recourse to sold assets for the unpaid balance. Purchaser foresight plays no role in this test. -/
namespace Talmud.VineyardWithFiveYearsLeft
open Catalog

def paragraph1 : List String := ["והא", "מעשים", "בכל", "יום", "דההוא", "גברא", "דמישכן", "ליה", "פרדיסא", "לחבריה", "לעשר", "שנין", "וקש", "לחמש", "שנין", "ואתא", "לקמייהו", "דרבנן", "וכתבו", "ליה", "טירפא"]
def paragraph2 : List String := ["התם", "נמי", "אינהו", "הוא", "דאפסידו", "אנפשייהו", "כיון", "דהוו", "ידעי", "דפרדיסא", "עביד", "דקיש", "לא", "איבעי", "להו", "למיזבן"]
def paragraph3 : List String := ["והלכתא", "אישתדוף", "בני", "חרי", "טרפא", "ממשעבדי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context95ap18 : List String := ["א\"ל", "רב", "יימר", "לרב", "אשי"]
def unsatisfied (term elapsed : Nat) := term - elapsed
def canReach (freeLost debtLeft _couldForesee : Bool) := freeLost && debtLeft
def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((context95ap18.drop 1).take 2 = ["רב", "יימר"]) else
  if p = «rav-ashi» then decide ((context95ap18.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 9 = ["דמישכן", "ליה", "פרדיסא", "לחבריה", "לעשר", "שנין", "וקש", "לחמש", "שנין"] ∧
     (words.drop 30).take 3 = ["דפרדיסא", "עביד", "דקיש"]) ∧
    (unsatisfied 10 5 = 5 ∧ (e ≤ 10 → unsatisfied 10 e + e = 10)) := by
  refine ⟨by decide, ?_⟩
  unfold unsatisfied
  omega

theorem consequence (unpaid a b : Bool) :
    ((words.drop 38).take 5 = ["אישתדוף", "בני", "חרי", "טרפא", "ממשעבדי"]) ∧
    (canReach true unpaid a = unpaid ∧ canReach true unpaid a = canReach true unpaid b) := by
  refine ⟨by decide, ?_⟩
  cases unpaid <;> cases a <;> cases b <;> decide

end Talmud.VineyardWithFiveYearsLeft

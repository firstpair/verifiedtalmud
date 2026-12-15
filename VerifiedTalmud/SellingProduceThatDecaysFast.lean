import VerifiedTalmud.Catalog
/-! 38a:7–8. View 0 is Rav Naḥman bar Yitzḥak, who has the court sell deposited produce that decays beyond its usual rate; view 1 is Rabbi Yoḥanan, whose concern that the owner designated it as teruma applies at any rate, so the produce is never sold. They differ exactly when the loss is excessive. The saying compares one kav of one’s own with nine of another’s; preferring the one forgoes eight. The Gemara calls it mere exaggeration. Its author, Rav Kahana, is left unnamed until the catalog splits his entries. -/
namespace Talmud.SellingProduceThatDecaysFast
open Catalog

def paragraph7 : List String := ["אדרב", "נחמן", "בר", "יצחק", "ודאי", "פליגא", "אדרב", "כהנא", "מי", "לימא", "פליגא", "כי", "קאמר", "רב", "כהנא", "בכדי", "חסרונן", "קאמר"]
def paragraph8 : List String := ["והא", "רוצה", "בקב", "שלו", "מתשעה", "קבין", "של", "חבירו", "קאמר", "גוזמא", "בעלמא"]

def words : List String := paragraph7 ++ paragraph8
abbrev courtSells (view : Nat) (excessLoss : Bool) : Bool := decide (view = 0) && excessLoss
abbrev lossIfOwnPreferred (own other : Nat) : Nat := other - own

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["אדרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 2 = ["ודאי", "פליגא"]) ∧
    ((courtSells 0 e != courtSells 1 e) = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (o t : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 22).take 4 = ["מתשעה", "קבין", "של", "חבירו"]) ∧
    (o = 1 → t = 9 → lossIfOwnPreferred o t = 8) := by
  refine ⟨by decide, ?_⟩
  unfold lossIfOwnPreferred
  omega

end Talmud.SellingProduceThatDecaysFast

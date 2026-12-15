import VerifiedTalmud.Catalog
/-! 41b:1–3. Consider only the original money and its proposed recovery by redemption. Before purchase the money remains available. Afterward this explanation requires redemption. The objection denies redemption for the bird and therefore removes this proposed route back to money. -/
namespace Talmud.BuyingTheBirdsAndTheRedemptionObjection
open Catalog

def paragraph1 : List String := ["מאי", "איכא", "למימר", "לא", "תימא", "ואח\"כ", "אמר", "אלא", "אימא", "ואחר", "כך", "לקח", "ואמר"]
def paragraph2 : List String := ["לקח", "מוסיף", "ומביא", "חובתו", "מאי", "ניהו"]
def paragraph3 : List String := ["דפריק", "ליה", "והא", "אין", "פדיון", "לעוף"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev funds69 (bought redeemable : Bool) := !bought || redeemable

theorem textualCase (r : Bool) :
    ((words.drop 3).take 10 = ["לא", "תימא", "ואח\"כ", "אמר", "אלא", "אימא", "ואחר", "כך", "לקח", "ואמר"] ∧
     (words.drop 13).take 6 = ["לקח", "מוסיף", "ומביא", "חובתו", "מאי", "ניהו"]) ∧
    (funds69 false r = true ∧ funds69 true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 19).take 6 = ["דפריק", "ליה", "והא", "אין", "פדיון", "לעוף"]) ∧
    (funds69 true true = true ∧ funds69 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuyingTheBirdsAndTheRedemptionObjection

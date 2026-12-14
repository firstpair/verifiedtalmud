import VerifiedTalmud.Catalog
/-! 80a:9–10. A se’a is six kav. Sumakhos tolerates a se’a on a camel and three kav on a donkey; beyond that the renter is liable. Rabbi Meir is not named here because the text abbreviates his name. A letekh is fifteen se’a and a se’a six kav, as the English glosses it. -/
namespace Talmud.ExtraLoadForCamelAndDonkey
open Catalog

def paragraph9 : List String := ["הכי", "קאמר", "היכא", "דלא", "שני", "חטין", "והביא", "חטין", "שעורין", "והביא", "שעורין", "כמה", "יוסיף", "על", "משאו", "ויהא", "חייב", "סומכוס", "אומר", "משום", "ר\"מ", "סאה", "לגמל", "שלשה", "קבין", "לחמור"]
def paragraph10 : List String := ["ת\"ש", "להביא", "לתך", "חטין", "והביא"]

def words : List String := paragraph9 ++ paragraph10
abbrev toleratedKav (camel : Bool) : Nat := if camel then 6 else 3
abbrev liableForExtra (camel : Bool) (extraKav : Nat) : Bool := decide (extraKav > toleratedKav camel)

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 17).take 1 = ["סומכוס"]) else
  false

theorem textualCase  :
    (inPassage «sumkhos» = true ∧
     (words.drop 21).take 5 = ["סאה", "לגמל", "שלשה", "קבין", "לחמור"]) ∧
    (toleratedKav true = 6 ∧ toleratedKav false = 3 ∧ liableForExtra false 4 = true ∧ liableForExtra true 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (letekh : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 27).take 3 = ["להביא", "לתך", "חטין"]) ∧
    (letekh = 15 → letekh * 6 = 90) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExtraLoadForCamelAndDonkey

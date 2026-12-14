import VerifiedTalmud.Catalog
/-! 40b:7–10. The flags record whether the produce was exchanged by sale and whether by redemption. Rabbi Elazar reads the verse as sale only, so the sanctity passes in a sale and not in a redemption; Rabbi Yoḥanan allows both. The number counts purchases made with the produce in succession. The last item purchased takes the sanctity and the produce itself stays forbidden, so after any purchase exactly two items are bound. -/
namespace Talmud.SabbaticalPriceAndExchange
open Catalog

def paragraph7 : List String := ["תניא", "כוותיה", "דר'", "אלעזר", "ותניא", "כוותיה", "דרבי", "יוחנן", "תניא", "כוותיה", "דרבי", "אלעזר", "שביעית", "תופסת", "את", "דמיה", "שנאמר", "כי", "יובל", "היא", "קדש", "תהיה", "לכם", "מה", "קדש", "תופס", "את", "דמיו", "ואסור", "אף", "שביעית", "תופסת", "את", "דמיה", "ואסורה"]
def paragraph8 : List String := ["אי", "מה", "קדש", "תופס", "דמיו", "ויוצא", "לחולין", "אף", "שביעית", "תופסת", "את", "דמיה", "ויוצאת", "לחולין", "תלמוד", "לומר", "תהיה", "בהוייתה", "תהא"]
def paragraph9 : List String := ["הא", "כיצד", "לקח", "בפירות", "שביעית", "בשר", "אלו", "ואלו", "מתבערין", "בשביעית", "לקח", "בבשר", "דגים", "יצא", "בשר", "ונכנסו", "דגים", "לקח", "בדגים", "יין", "יצאו", "דגים", "ונכנס", "יין", "לקח", "ביין", "שמן", "יצא", "יין", "ונכנס", "שמן"]
def paragraph10 : List String := ["הא", "כיצד", "אחרון", "אחרון", "נכנס", "בשביעית", "ופרי", "עצמו", "אסור", "מדקתני", "לקח", "לקח", "אלמא", "דרך", "מקח", "אין", "דרך", "חילול", "לא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev elazarTakes (bySale byRedemption : Bool) := bySale && !byRedemption
abbrev yochananTakes (bySale byRedemption : Bool) := bySale || byRedemption
abbrev bound (purchases : Nat) : Nat := if purchases = 0 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 2 = ["דרבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 5 = ["שביעית", "תופסת", "את", "דמיה", "ואסורה"]) ∧
    ((elazarTakes s r = true → yochananTakes s r = true) ∧ elazarTakes false true = false ∧ yochananTakes false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 87).take 7 = ["אחרון", "אחרון", "נכנס", "בשביעית", "ופרי", "עצמו", "אסור"]) ∧
    (n ≥ 1 → bound n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  unfold bound
  split <;> omega

end Talmud.SabbaticalPriceAndExchange

import VerifiedTalmud.Catalog
/-! 90a:5–6. The flags say whether the unwitting are penalized and whether the impure payment was intentional. On Rabbi Meir’s view, as explained, the one who paid intentionally must pay again with pure non-sacred produce. Rav Aḥa son of Rav Ika: whether the unwitting payer is penalized because of the intentional one. Sumakhos does not penalize him, so an unwitting impure payment stands. -/
namespace Talmud.UnwittingPaymentPenalized
open Catalog

def paragraph5 : List String := ["מאי", "אין", "תשלומיו", "תשלומין", "דקאמר", "רבי", "מאיר", "דבעי", "למיהדר", "שלומי", "חולין", "טהורין", "אי", "הכי", "סומכוס", "היינו", "רבנן"]
def paragraph6 : List String := ["אמר", "רב", "אחא", "בריה", "דרב", "איקא", "קנסו", "שוגג", "אטו", "מזיד", "איכא", "בינייהו"]

def words : List String := paragraph5 ++ paragraph6
abbrev mustRepay (penalizesUnwitting intentional : Bool) : Bool := intentional || penalizesUnwitting
abbrev unwittingPenalized (sage : Person) : Bool := !decide (sage = «sumkhos»)
abbrev explainedFor : Person := «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["דקאמר", "רבי", "מאיר"]) else
  if p = «sumkhos» then decide ((words.drop 14).take 1 = ["סומכוס"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 18).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 7).take 5 = ["דבעי", "למיהדר", "שלומי", "חולין", "טהורין"]) ∧
    (explainedFor = «rabbi-meir» ∧ mustRepay p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 23).take 6 = ["קנסו", "שוגג", "אטו", "מזיד", "איכא", "בינייהו"]) ∧
    (mustRepay (unwittingPenalized «sumkhos») false = false ∧ mustRepay (unwittingPenalized «rabbi-meir») false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnwittingPaymentPenalized

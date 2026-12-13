import VerifiedTalmud.Catalog
/-! 3a:3. Minimum attendance in the two accounts of delivery. Neither count is attributed individually. -/
namespace Talmud.DeliveryAudienceSize
open Catalog

def words : List String := ["כיון", "דאמר", "מר", "בפני", "כמה", "נותנו", "לה", "רבי", "יוחנן", "ור'", "חנינא", "חד", "אמר", "בפני", "ב'", "וחד", "אמר", "בפני", "ג'", "מעיקרא", "מידק", "דייק", "ולא", "אתי", "לאורועי", "נפשיה"]

def enough (three : Bool) (n : Nat) : Prop := if three then 3 ≤ n else 2 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 2 = ["ור'", "חנינא"]) else
  false

theorem distinguishingSize (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 11).take 4 = ["חד", "אמר", "בפני", "ב'"] ∧
     (words.drop 15).take 4 = ["וחד", "אמר", "בפני", "ג'"]) ∧
    ((enough false n ∧ ¬ enough true n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [enough]
  omega

theorem minimum (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 4 = ["בפני", "כמה", "נותנו", "לה"] ∧
     (words.drop 19).take 3 = ["מעיקרא", "מידק", "דייק"]) ∧
    ((∀ t, enough t n) ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [Bool.forall_bool, enough]
  omega

end Talmud.DeliveryAudienceSize

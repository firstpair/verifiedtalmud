import VerifiedTalmud.Catalog
/-! 14b:15. Use whole handbreadths. This tests Rava’s two stated failure conditions alone, without certifying the rest of the alley. Reduce both gaps by the same amount with a floor of zero. At two handbreadths neither stated failure remains. -/
namespace Talmud.RavaAlleyGaps
open Catalog

def words : List String := ["אמר", "רבא", "עשה", "לחי", "למבוי", "והגביהו", "מן", "הקרקע", "שלשה", "או", "שהפליגו", "מן", "הכותל", "שלשה", "לא", "עשה", "ולא", "כלום", "אפילו", "לרשב\"ג", "דאמר", "אמרינן", "לבוד", "הני", "מילי", "למעלה", "אבל", "למטה", "כיון", "דהויא", "מחיצה", "שהגדיין", "בוקעין", "בה", "לא", "קאמר:"]

def failsGap (floor wall : Nat) := 3 ≤ floor ∨ 3 ≤ wall

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 19).take 1 = ["לרשב\"ג"]) else
  false

theorem textualCase (f w : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 4 = ["והגביהו", "מן", "הקרקע", "שלשה"] ∧
     (words.drop 10).take 4 = ["שהפליגו", "מן", "הכותל", "שלשה"]) ∧
    (failsGap f w ↔ 3 ≤ max f w) := by
  refine ⟨by decide, ?_⟩
  unfold failsGap
  omega

theorem consequence (f w r : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 4 = ["לא", "עשה", "ולא", "כלום"] ∧
     (words.drop 26).take 8 = ["אבל", "למטה", "כיון", "דהויא", "מחיצה", "שהגדיין", "בוקעין", "בה"]) ∧
    (¬ failsGap (f-r) (w-r) ↔ max f w - 2 ≤ r) := by
  refine ⟨by decide, ?_⟩
  unfold failsGap
  omega

end Talmud.RavaAlleyGaps

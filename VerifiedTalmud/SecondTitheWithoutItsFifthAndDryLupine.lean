import VerifiedTalmud.Catalog
/-! 127b:20–21. The first flag marks payment of the principal, the second of the added fifth. The fifth does not hold back the redemption, so once the principal is paid the produce is ordinary and may be moved. The first flag marks dry lupine, the second bitterness. Dry lupine is goat food and may be moved; moist lupine is bitter, goats do not eat it, and it may not be moved. -/
namespace Talmud.SecondTitheWithoutItsFifthAndDryLupine
open Catalog

def paragraph20 : List String := ["ומעשר", "שני", "וכו':", "פשיטא", "לא", "צריכא", "שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש", "הא", "קמ\"ל", "דאין", "חומש", "מעכב:"]
def paragraph21 : List String := ["והתורמס", "היבש", "כו':", "דווקא", "יבש", "אבל", "לח", "לא", "מ\"ט", "כיון", "דמריר", "לא", "אכלה:"]

def words : List String := paragraph20 ++ paragraph21
abbrev movable (principalPaid fifthPaid : Bool) : Bool := principalPaid
abbrev lupineMovable (dry bitter : Bool) : Bool := dry || !bitter

theorem textualCase (f : Bool) :
    ((words.drop 6).take 7 = ["שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש"]) ∧
    (movable true false = true ∧ movable false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    ((words.drop 21).take 5 = ["דווקא", "יבש", "אבל", "לח", "לא"]) ∧
    (lupineMovable true b = true ∧ lupineMovable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SecondTitheWithoutItsFifthAndDryLupine

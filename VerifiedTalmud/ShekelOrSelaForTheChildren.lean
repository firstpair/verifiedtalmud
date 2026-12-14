import VerifiedTalmud.Catalog
/-! 129a:13. Amounts are in shekels; a sela is two shekels. Where they are fit to receive a sela he gives a sela: the instruction sets a floor, not a cap. Rav Sheshet cites this baraita as his source. An explicit limit binds: only the shekel is given, whatever the need. -/
namespace Talmud.ShekelOrSelaForTheChildren
open Catalog

def words : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דתניא", "האומר", "תנו", "שקל", "לבני", "בשבת", "וראוין", "ליתן", "סלע", "נותן", "להן", "סלע", "ואם", "אמר", "אל", "תתנו", "להן", "אלא", "שקל", "אין", "נותנין", "להן", "אלא", "שקל", "ואם", "אמר", "אם", "מתו"]

abbrev weekly (said fitFor : Nat) : Nat := max said fitFor
abbrev restrictedPay (said fitFor : Nat) : Nat := said

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 4 = ["אמר", "רב", "ששת", "מנא"]) else
  false

theorem textualCase (s f : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 5 = ["האומר", "תנו", "שקל", "לבני", "בשבת"]) ∧
    (s = 1 → f = 2 → weekly s f = 2) := by
  refine ⟨by decide, ?_⟩
  unfold weekly
  omega

theorem consequence (s f : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 18).take 6 = ["ואם", "אמר", "אל", "תתנו", "להן", "אלא"]) ∧
    (s = 1 → f = 2 → restrictedPay s f = 1) := by
  refine ⟨by decide, ?_⟩
  unfold restrictedPay
  omega

end Talmud.ShekelOrSelaForTheChildren

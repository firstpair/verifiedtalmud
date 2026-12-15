import VerifiedTalmud.Catalog
/-! 34a:1–3. Use distinct integer positions. Put the accompanying meal offering before the griddle cakes and both before libations. Assume there are no intervening rites in the modeled sequence. -/
namespace Talmud.TheGriddleCakesBetweenOfferings
open Catalog

def paragraph1 : List String := ["ת\"ל", "(ויקרא", "ו,", "ה)", "וערך", "עליה", "העולה", "ואמר", "רבא", "העולה", "היא", "עולה", "ראשונה"]
def paragraph2 : List String := ["ומנחה", "לחביתין", "עולה", "ומנחה"]
def paragraph3 : List String := ["וחביתין", "לנסכים", "שום", "מנחה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev ordered (burnt meal cakes wine : Nat) := burnt < meal ∧ meal < cakes ∧ cakes < wine

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (b m c w : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["ואמר", "רבא", "העולה", "היא", "עולה", "ראשונה"] ∧
     (words.drop 13).take 4 = ["ומנחה", "לחביתין", "עולה", "ומנחה"] ∧
     (words.drop 17).take 4 = ["וחביתין", "לנסכים", "שום", "מנחה"]) ∧
    (ordered b m c w → b + 3 ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold ordered
  omega

theorem consequence (b m c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 2 = ["ומנחה", "לחביתין"] ∧
     (words.drop 17).take 2 = ["וחביתין", "לנסכים"]) ∧
    (ordered b m c (b+3) → m = b+1 ∧ c = b+2) := by
  refine ⟨by decide, ?_⟩
  unfold ordered
  omega

end Talmud.TheGriddleCakesBetweenOfferings

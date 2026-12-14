import VerifiedTalmud.Catalog
/-! 120b:5–6. “Heads of the tribes” teaches that a single expert may dissolve vows; without an expert three laymen are needed (as the Gemara goes on to discuss). The flag marks an expert, the number counts the judges. Rav Sheshet: as a vow may be released by request to a Sage, so may a consecration. The flags mark a vow and a consecration; either may be released. -/
namespace Talmud.SingleExpertAndRequestForConsecration
open Catalog

def paragraph5 : List String := ["והא", "ראשי", "המטות", "כתיב", "ביה", "כדאמר", "רב", "חסדא", "אמר", "רבי", "יוחנן", "ביחיד", "מומחה", "ה\"נ", "ביחיד", "מומחה"]
def paragraph6 : List String := ["ומה", "כאן", "ראשי", "המטות", "אף", "להלן", "ראשי", "המטות", "למאי", "הלכתא", "אמר", "רב", "ששת", "לומר", "שיש", "שאלה", "בהקדש"]

def words : List String := paragraph5 ++ paragraph6
abbrev canRelease (expert : Bool) (judges : Nat) : Bool := expert || judges ≥ 3
abbrev releasable (vow consecration : Bool) := vow || consecration

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 3 = ["כדאמר", "רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 4 = ["אמר", "רבי", "יוחנן", "ביחיד"]) else
  if p = «rav-sheshet» then decide ((words.drop 26).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 2 = ["ביחיד", "מומחה"]) ∧
    (canRelease true 1 = true ∧ canRelease false 3 = true ∧ canRelease false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 4 = ["לומר", "שיש", "שאלה", "בהקדש"]) ∧
    (releasable v c = false ↔ v = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> decide

end Talmud.SingleExpertAndRequestForConsecration

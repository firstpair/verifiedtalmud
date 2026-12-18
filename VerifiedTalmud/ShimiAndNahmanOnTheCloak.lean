import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 101a:13–14. Isolate only the objection to wearing out the cloak. Require positive value to remain under the capital view, and drop that requirement under the yield view. Model successive uses by their aggregate wear. The last increment consumes the balance exactly when the cumulative wear reaches the initial value. -/
namespace Talmud.ShimiAndNahmanOnTheCloak
open Catalog

def paragraph13 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "ש\"מ", "מדרב", "כהנא", "עיילא", "ליה", "גלימא", "קרנא", "הוי", "ולא", "מכסי", "לה", "ואזיל", "עד", "דבלי"]
def paragraph14 : List String := ["והאמר", "רב", "נחמן", "פירא", "הוי", "דרב", "נחמן", "פליגא:"]

def words : List String := paragraph13 ++ paragraph14
def permitted (capital : Bool) (remaining wear : Nat) := !capital || decide (wear < remaining)

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 1).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 2 = ["רב", "נחמן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph13.drop 6).take 2 = ["מדרב", "כהנא"]) else
  false

theorem textualCase (r w : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 2 = ["קרנא", "הוי"] ∧
     (words.drop 17).take 2 = ["עד", "דבלי"] ∧
     (words.drop 22).take 2 = ["פירא", "הוי"]) ∧
    (permitted true r w ≠ permitted false r w ↔ r ≤ w)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [permitted]

theorem consequence (r a b : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 1 = ["גלימא"] ∧
     (words.drop 13).take 3 = ["ולא", "מכסי", "לה"] ∧
     (words.drop 24).take 3 = ["דרב", "נחמן", "פליגא:"]) ∧
    (a < r → (permitted true (r-a) b = false ↔ r ≤ a+b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [permitted]; omega

end Talmud.ShimiAndNahmanOnTheCloak

import VerifiedTalmud.Catalog
/-! 34b:1. Count elapsed months. Reaching twelve is taken to satisfy “after twelve months.” The same threshold serves the cases of both sages named here. -/
namespace Talmud.TwelveMonthVessels
open Catalog

def words : List String := ["אבטא", "דטייעי", "בתר", "תריסר", "ירחי", "שתא", "שרי", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "הני", "פורצני", "דארמאי", "בתר", "תריסר", "ירחי", "שתא", "שרי", "אמר", "רב", "אחא", "בריה", "דרבא", "הני", "גולפי", "שחימי", "ואוכמי", "בתר", "תריסר", "ירחי", "שתא", "שרי:"]

def permitted (months : Nat) := 12 ≤ months

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 9).take 4 = ["אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 23).take 3 = ["אחא", "בריה", "דרבא"]) else
  false

theorem textualCase (m k : Nat) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 2).take 5 = ["בתר", "תריסר", "ירחי", "שתא", "שרי"]) ∧
    (permitted m → permitted (m + k)) := by
  refine ⟨by decide, ?_⟩
  unfold permitted
  omega

theorem consequence (m k : Nat) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 21).take 9 = ["אמר", "רב", "אחא", "בריה", "דרבא", "הני", "גולפי", "שחימי", "ואוכמי"]) ∧
    (m < 12 → (permitted (m + k) ↔ 12 - m ≤ k)) := by
  refine ⟨by decide, ?_⟩
  unfold permitted
  omega

end Talmud.TwelveMonthVessels

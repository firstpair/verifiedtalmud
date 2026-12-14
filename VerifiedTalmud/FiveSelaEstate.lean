import VerifiedTalmud.Catalog
/-! 48a:7–8. Days are counted from the birth. Rava says a large estate pays in any case; the Mishnah’s case is an estate of only five sela. The estate is counted in half-sela, so five sela are ten. By Rav Asi’s rule half is held as heirs and half as purchasers, which leaves less than the five sela owed. -/
namespace Talmud.FiveSelaEstate
open Catalog

def paragraph7 : List String := ["אלא", "אמר", "רבא", "לעולם", "שמת", "לאחר", "ל'", "יום", "ואי", "דאיכא", "נכסי", "טובא", "ה\"נ", "דשקיל", "והכא", "במאי", "עסקינן", "כגון", "דליכא", "אלא", "חמש", "סלעים"]
def paragraph8 : List String := ["ודכולי", "עלמא", "אית", "להו", "דרב", "אסי", "דאמר", "רב", "אסי", "האחין", "שחלקו", "מחצה", "יורשין", "ומחצה", "לקוחות", "ודכולי", "עלמא", "מלוה", "הכתובה", "בתורה"]

def words : List String := paragraph7 ++ paragraph8
abbrev lienAttached (dayOfDeath : Nat) := decide (30 < dayOfDeath)
abbrev heirsHalf (estateInHalfSela : Nat) : Nat := estateInHalfSela / 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "לעולם"]) else
  if p = «rav-assi» then decide ((words.drop 26).take 2 = ["דרב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 8).take 4 = ["ואי", "דאיכא", "נכסי", "טובא"] ∧
     (words.drop 18).take 4 = ["דליכא", "אלא", "חמש", "סלעים"]) ∧
    (lienAttached 31 = true ∧ lienAttached 30 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 31).take 6 = ["האחין", "שחלקו", "מחצה", "יורשין", "ומחצה", "לקוחות"]) ∧
    (heirsHalf 10 = 5 ∧ heirsHalf 10 < 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveSelaEstate

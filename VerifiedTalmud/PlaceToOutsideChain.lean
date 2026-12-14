import VerifiedTalmud.Catalog
/-! 51a:8. Count seven derivation steps over four terms. Each term is linked to itself and to the next, except that the last has no successor. Take the two thousand cubits of the verse on each of two opposite sides. -/
namespace Talmud.PlaceToOutsideChain
open Catalog

def words : List String := ["מנא", "לן", "אמר", "רב", "חסדא", "למדנו", "מקום", "ממקום", "ומקום", "מניסה", "וניסה", "מניסה", "וניסה", "מגבול", "וגבול", "מגבול", "וגבול", "מחוץ", "וחוץ", "מחוץ", "דכתיב", "(במדבר", "לה,", "ה)", "ומדותם", "מחוץ", "לעיר", "את", "פאת", "קדמה", "אלפים", "באמה", "וגו'"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 1 = ["חסדא"]) else
  false

theorem textualCase (k t : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 15 = ["למדנו", "מקום", "ממקום", "ומקום", "מניסה", "וניסה", "מניסה", "וניסה", "מגבול", "וגבול", "מגבול", "וגבול", "מחוץ", "וחוץ", "מחוץ"]) ∧
    (k = 7 → t = 4 → k = 2*t - 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 30).take 2 = ["אלפים", "באמה"]) ∧
    (a = 2000 → 2*a = 4000) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PlaceToOutsideChain

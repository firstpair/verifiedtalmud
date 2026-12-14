import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:20–21. The measure of Rav Yeḥiel, a handful, is applied here. The shortfall is zero once the amount reaches it. Count hops and green grain, each given its own measure. The measure for green grain is a farmers’ bundle, reported in Rav’s name. -/
namespace Talmud.HandfulOfHops
open Catalog

def paragraph20 : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "רב", "כשות", "וחזיז", "מערבין", "בהן", "ומברכין", "עליהם", "בורא", "פרי", "האדמה", "כשות", "בכמה", "כדאמר", "רב", "יחיאל", "כמלא", "היד", "הכא", "נמי", "כמלא", "היד"]
def paragraph21 : List String := ["חזיז", "בכמה", "אמר", "רבה", "בר", "טוביה", "בר", "יצחק", "אמר", "רב", "כמלא", "אוזילתא", "דאיכרי"]

def words : List String := paragraph20 ++ paragraph21
abbrev enough (amount handful : Nat) : Nat := handful - amount

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "כשות"]) else
  if p = «rav-yehiel» then decide ((words.drop 19).take 1 = ["יחיאל"]) else
  false

theorem textualCase (amount handful : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yehiel» = true ∧
     (words.drop 15).take 11 = ["כשות", "בכמה", "כדאמר", "רב", "יחיאל", "כמלא", "היד", "הכא", "נמי", "כמלא", "היד"]) ∧
    (handful ≤ amount → enough amount handful = 0) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem consequence (hops grain : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yehiel» = true ∧
     (words.drop 26).take 2 = ["חזיז", "בכמה"] ∧
     (words.drop 36).take 3 = ["כמלא", "אוזילתא", "דאיכרי"]) ∧
    (hops = 1 → grain = 1 → hops + grain = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HandfulOfHops

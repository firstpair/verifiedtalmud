import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:14–15. View 1 is Rav Pappa’s reason of honor; view 2 is Rabba bar Shimi’s reason of quarrels. When the one who passes before the ark serves without pay, honor still applies and quarrels are not expected. -/
namespace Talmud.HonorOrQuarrel
open Catalog

def paragraph14 : List String := ["גמ׳", "מ\"ט", "רב", "פפא", "אמר", "משום", "כבוד", "רבה", "בר", "שימי", "אמר", "משום", "דאתי", "לאינצויי"]
def paragraph15 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דעביד", "בחנם"]

def words : List String := paragraph14 ++ paragraph15
abbrev reasonApplies (view : Nat) (servesFree : Bool) := if view = 1 then true else !servesFree

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rabbah-b-shimi» then decide ((words.drop 7).take 3 = ["רבה", "בר", "שימי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbah-b-shimi» = true ∧
     (words.drop 2).take 12 = ["רב", "פפא", "אמר", "משום", "כבוד", "רבה", "בר", "שימי", "אמר", "משום", "דאתי", "לאינצויי"]) ∧
    (reasonApplies 1 f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbah-b-shimi» = true ∧
     (words.drop 16).take 4 = ["איכא", "בינייהו", "דעביד", "בחנם"]) ∧
    (reasonApplies 1 true = true ∧ reasonApplies 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HonorOrQuarrel

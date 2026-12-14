import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40a:7–8. Rav Shemaya objects that the reason given would permit immediate use to the learned. The rule Rava states has no such term. Let t be the time elapsed after nightfall and c the time the cutting would take. -/
namespace Talmud.MyrtleCutOnFestival
open Catalog

def paragraph7 : List String := ["הנהו", "בני", "גננא", "דגזו", "להו", "אסא", "בי\"ט", "שני", "לאורתא", "שרא", "להו", "רבינא", "לאורוחי", "ביה", "לאלתר", "א\"ל", "רבא", "בר", "תחליפא", "לרבינא", "ליסר", "להו", "מר", "מפני", "שאינן", "בני", "תורה"]
def paragraph8 : List String := ["מתקיף", "לה", "רב", "שמעיה", "טעמא", "דאינן", "בני", "תורה", "הא", "בני", "תורה", "שרי", "והא", "בעינן", "בכדי", "שיעשו", "אזלו", "שיילוה", "לרבא", "אמר", "להו", "בעינן", "בכדי", "שיעשו:"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayUse (waited : Bool) := waited

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 30).take 1 = ["שמעיה"]) else
  if p = «rava» then decide ((words.drop 45).take 1 = ["לרבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-shemaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 8 = ["טעמא", "דאינן", "בני", "תורה", "הא", "בני", "תורה", "שרי"]) ∧
    (mayUse w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c t : Nat) :
    (inPassage «rav-shemaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 48).take 3 = ["בעינן", "בכדי", "שיעשו:"]) ∧
    (c ≤ t → ∃ r, t = c + r) := by
  refine ⟨by decide, ?_⟩
  exact fun h => ⟨t - c, by omega⟩

end Talmud.MyrtleCutOnFestival

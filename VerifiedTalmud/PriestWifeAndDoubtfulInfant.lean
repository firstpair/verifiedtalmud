import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 136b:1–3. The first flag marks the wife of a priest. The second selects the version Rav Sherevya reports. In that version both the wife of an Israelite and the wife of a priest perform ḥalitza. Ravina, who reports the retraction, is left unnamed because two sages bear the name. -/
namespace Talmud.PriestWifeAndDoubtfulInfant
open Catalog

def paragraph1 : List String := ["אם", "אשת", "ישראל", "היא", "חולצת", "אם", "אשת", "כהן", "היא", "אינה", "חולצת"]
def paragraph2 : List String := ["ורב", "שרביא", "משמיה", "דרבא", "אמר", "אחת", "זו", "ואחת", "זו", "חולצת"]
def paragraph3 : List String := ["אמר", "ליה", "רבינא", "לרב", "שרביא", "באורתא", "אמר", "רבא", "הכי", "לצפרא", "הדר", "ביה", "אמר", "ליה", "שריתוה", "יהא", "רעוא", "דתשרו", "תרבא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev halitzah (priestWife eveningVersion : Bool) := !priestWife || eveningVersion

def inPassage (p : Person) : Bool :=
  if p = «rav-sherevya» then decide ((words.drop 12).take 1 = ["שרביא"]) else
  if p = «rava» then decide ((words.drop 13).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-sherevya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["אם", "אשת", "כהן", "היא", "אינה", "חולצת"]) ∧
    (halitzah p false = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-sherevya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 4 = ["באורתא", "אמר", "רבא", "הכי"]) ∧
    (halitzah p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriestWifeAndDoubtfulInfant

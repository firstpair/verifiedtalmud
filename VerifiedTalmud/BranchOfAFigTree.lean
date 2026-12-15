import VerifiedTalmud.Catalog
/-! 41a:21–22. Because the defendant picked a fig on Shabbat and was to be executed for that act itself. The flags mark picking on Shabbat and stabbing with a fig branch. Ben Zakkai is Rabban Yoḥanan ben Zakkai, as the Gemara treats him (Sanhedrin 41a). The murderer stabbed the victim with a fig branch, so the stems bear on the act of killing itself. -/
namespace Talmud.BranchOfAFigTree
open Catalog

def paragraph21 : List String := ["ת\"ש", "מעשה", "ובדק", "בן", "זכאי", "בעוקצי", "תאנה", "אמר", "רמי", "בר", "חמא", "כגון", "שעקץ", "תאנה", "בשבת", "דעלה", "קא", "מיקטיל"]
def paragraph22 : List String := ["והא", "תניא", "אמרו", "לו", "תחת", "תאנה", "הרגו", "אלא", "אמר", "רמי", "בר", "חמא", "כגון", "ששפדו", "בייחור", "של", "תאנה"]

def words : List String := paragraph21 ++ paragraph22
abbrev stemsMatter (pickedOnShabbat impaledWithBranch : Bool) : Bool := pickedOnShabbat || impaledWithBranch

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 3).take 2 = ["בן", "זכאי"]) else
  if p = «rami-b-hama» then decide ((words.drop 8).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 11).take 4 = ["כגון", "שעקץ", "תאנה", "בשבת"]) ∧
    (stemsMatter true i = true ∧ stemsMatter false false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 30).take 5 = ["כגון", "ששפדו", "בייחור", "של", "תאנה"]) ∧
    (stemsMatter p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BranchOfAFigTree

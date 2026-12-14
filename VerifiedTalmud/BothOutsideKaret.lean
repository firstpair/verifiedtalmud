import VerifiedTalmud.Catalog
/-! 81a:7–9. The first flag marks both animals slaughtered outside and the second Rabbi Shimon’s view, in the reading Rava gives the teaching. Only the first, on either view. The views differ there on whether the second offering is valid. -/
namespace Talmud.BothOutsideKaret
open Catalog

def paragraph7 : List String := ["ואמר", "רבא", "ואמרי", "לה", "כדי", "חסורי", "מיחסרא", "והכי", "קתני", "קדשים", "שניהם", "בחוץ", "לרבנן", "ראשון", "ענוש", "כרת", "שני", "פסול", "ופטור", "מלאו", "דשחוטי", "חוץ"]
def paragraph8 : List String := ["לרבי", "שמעון", "שניהם", "ענושים", "כרת"]
def paragraph9 : List String := ["אחד", "בחוץ", "ואחד", "בפנים", "לרבנן", "ראשון", "ענוש", "כרת", "שני", "פסול", "ופטור", "לרבי", "שמעון", "שני", "כשר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev karetCount (bothOutside shimonView : Bool) : Nat := if bothOutside then (if shimonView then 2 else 1) else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 5 = ["לרבי", "שמעון", "שניהם", "ענושים", "כרת"]) ∧
    (karetCount true s = 2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 11 = ["אחד", "בחוץ", "ואחד", "בפנים", "לרבנן", "ראשון", "ענוש", "כרת", "שני", "פסול", "ופטור"]) ∧
    (karetCount false s = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BothOutsideKaret

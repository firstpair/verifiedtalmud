import VerifiedTalmud.Catalog
/-! 49b:12–13. The first flag records that the idol broke, the second selects Rav’s view. For Rav every sliver needs revoking. With the second flag false the rule is Shmuel’s: only an idol in its natural, unbroken form needs revoking. -/
namespace Talmud.BrokenIdolEverySliver
open Catalog

def paragraph12 : List String := ["איתמר", "עבודת", "כוכבים", "שנשתברה", "רב", "אמר", "צריך", "לבטל", "כל", "קיסם", "וקיסם", "ושמואל", "אמר", "עבודת", "כוכבים", "אינה", "בטלה", "אלא", "דרך", "גדילתה"]
def paragraph13 : List String := ["אדרבה", "דרך", "גדילתה", "מי", "מבטלא", "אלא", "ה\"ק", "אין", "עבודת", "כוכבים", "צריכה", "לבטל", "אלא", "דרך", "גדילתה"]

def words : List String := paragraph12 ++ paragraph13
abbrev needsRevoking (broken ravView : Bool) := ravView || !broken

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["רב", "אמר", "צריך"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 5 = ["צריך", "לבטל", "כל", "קיסם", "וקיסם"]) ∧
    (needsRevoking b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 8 = ["אין", "עבודת", "כוכבים", "צריכה", "לבטל", "אלא", "דרך", "גדילתה"]) ∧
    (needsRevoking b false = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrokenIdolEverySliver

import VerifiedTalmud.Catalog
/-! 4a:7–8. The second flag marks the added time before or after the Sabbatical Year itself. Rav Ashi’s objection assumes that it cannot; the first flag marks a rule resting on tradition or on a verse. -/
namespace Talmud.SabbathAnalogyForAddedTime
open Catalog

def paragraph7 : List String := ["מאי", "טעמא", "גמר", "שבת", "שבת", "משבת", "בראשית", "מה", "להלן", "היא", "אסורה", "לפניה", "ולאחריה", "מותרין", "אף", "כאן", "היא", "אסורה", "לפניה", "ולאחריה", "מותרין"]
def paragraph8 : List String := ["מתקיף", "לה", "רב", "אשי", "מאן", "דאמר", "הלכתא", "אתיא", "גזרה", "שוה", "עקרה", "הלכתא", "ומאן", "דאמר", "קרא", "אתיא", "גזרה", "שוה", "עקרה", "קרא"]

def words : List String := paragraph7 ++ paragraph8
abbrev plowingForbidden (inSeventhYear addedTime : Bool) := inSeventhYear && !addedTime
abbrev stands (traditionOrVerse analogyAgainst : Bool) := traditionOrVerse || !analogyAgainst

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 23).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 7 = ["מה", "להלן", "היא", "אסורה", "לפניה", "ולאחריה", "מותרין"]) ∧
    (plowingForbidden true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 29).take 4 = ["גזרה", "שוה", "עקרה", "הלכתא"]) ∧
    (stands true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SabbathAnalogyForAddedTime

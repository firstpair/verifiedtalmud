import VerifiedTalmud.Catalog
/-! 139a:3–4. Divide equally. Not heeded. -/
namespace Talmud.BrothersDivideEqually
open Catalog

def paragraph3 : List String := ["מתני׳", "הניח", "בנים", "גדולים", "וקטנים", "אין", "הגדולים", "מתפרנסין", "על", "ידי", "הקטנים", "ולא", "הקטנים", "נזונין", "על", "הגדולים", "אלא", "חולקין", "בשוה"]
def paragraph4 : List String := ["נשאו", "הגדולים", "ישאו", "הקטנים", "ואם", "אמרו", "קטנים", "הרי", "אנו", "נושאין", "כדרך", "שנשאתם", "אתם", "אין", "שומעין", "להם", "אלא", "מה", "שנתן", "להם", "אביהם", "נתן"]

def words : List String := paragraph3 ++ paragraph4
abbrev equal3852 : Bool := true

theorem textualCase  :
    ((words.drop 16).take 3 = ["אלא", "חולקין", "בשוה"]) ∧
    (equal3852 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 3 = ["אין", "שומעין", "להם"]) ∧
    (equal3852 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrothersDivideEqually

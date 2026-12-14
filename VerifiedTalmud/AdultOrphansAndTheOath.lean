import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 50a:17–18. The first flag marks adult orphans, the second the matter of the oath. Minors are included in every case. Perhaps adults are included only for the oath, where an adult is like a minor in his father’s affairs, and not for collection from the poorest land. -/
namespace Talmud.AdultOrphansAndTheOath
open Catalog

def paragraph17 : List String := ["ת\"ש", "דתני", "אביי", "קשישא", "יתומין", "שאמרו", "גדולים", "וא\"צ", "לומר", "קטנים"]
def paragraph18 : List String := ["ודלמא", "הני", "מילי", "לענין", "שבועה", "דגדול", "במילי", "דאבוה", "כקטן", "דמי", "אבל", "לענין", "זבורית", "לא"]

def words : List String := paragraph17 ++ paragraph18
abbrev included (adult forOath : Bool) := !adult || forOath

def inPassage (p : Person) : Bool :=
  if p = «abaye-the-elder» then decide ((words.drop 1).take 3 = ["דתני", "אביי", "קשישא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abaye-the-elder» = true ∧
     (words.drop 4).take 3 = ["יתומין", "שאמרו", "גדולים"]) ∧
    (included false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye-the-elder» = true ∧
     (words.drop 10).take 5 = ["ודלמא", "הני", "מילי", "לענין", "שבועה"]) ∧
    (included true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AdultOrphansAndTheOath

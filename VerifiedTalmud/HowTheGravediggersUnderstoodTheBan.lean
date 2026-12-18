import VerifiedTalmud.Catalog
import VerifiedTalmud.GravediggersOnTheFestival
/-! 26b:29. In the dialogue continuing 26b:27–28, Rav Pappa objects that the ban should have alerted the gravediggers. Model a warning taken as correction as displacing their prior belief that burial was a commandment. Rav Huna son of Rav Yehoshua answers that they took the ban as atonement. Retain the earlier eligibility test and hold their initial conviction fixed. The two speakers are explicit in the aligned translation. -/
namespace Talmud.HowTheGravediggersUnderstoodTheBan
open Catalog

def words : List String := ["והא", "קא", "משמתינא", "להו", "סברי", "כפרה", "קא", "עבדי", "לן", "רבנן:"]

abbrev persists1471 (mitzva ban atonement : Bool) := mitzva && (!ban || atonement)
abbrev disq1471 (m b a : Bool) := Talmud.GravediggersOnTheFestival.disqualified true (persists1471 m b a)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["והא", "קא", "משמתינא", "להו"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 4).take 6 = ["סברי", "כפרה", "קא", "עבדי", "לן", "רבנן:"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 4 = ["והא", "קא", "משמתינא", "להו"]) ∧
    (disq1471 m true false ≠ disq1471 m false false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 4).take 6 = ["סברי", "כפרה", "קא", "עבדי", "לן", "רבנן:"]) ∧
    (disq1471 true b a = false ↔ b = false ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.HowTheGravediggersUnderstoodTheBan

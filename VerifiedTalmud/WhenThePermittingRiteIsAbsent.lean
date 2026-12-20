import VerifiedTalmud.Catalog
/-! 34a:10. Compare the completion of permitting rites with sanctification in a vessel. For the wood and frankincense objection in Rava’s discussion, the second event can stand in for the first. The two alternatives concern the onset of the rule for consumption in impurity. Holding vessel sanctification fixed, completion matters only for items with permitting rites. -/
namespace Talmud.WhenThePermittingRiteIsAbsent
open Catalog

def words : List String := ["דתנן", "כל", "שיש", "לו", "מתירים", "משקרבו", "מתיריו", "כל", "שאין", "לו", "מתירין", "משקדש", "בכלי"]
def context34ap7 : List String := ["ורבא", "אמר", "מחלוקת", "בטומאת", "הגוף", "אבל", "בטומאת", "בשר", "דברי", "הכל", "אינו", "לוקה", "מאי", "טעמא", "כיון", "דלא", "קרינא", "ביה", "(ויקרא", "ז,", "כ)", "וטומאתו", "עליו", "ונכרתה", "לא", "קרינא", "ביה", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל"]
def context34ap8 : List String := ["והאמר", "מר", "והבשר", "לרבות", "עצים", "ולבונה"]
def context34ap9 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שקדשו", "בכלי", "דנעשה", "כמי", "שקרבו", "כל", "מתיריו"]


def onset (hasActs doneActs vessel : Bool) := if hasActs then doneActs else vessel

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context34ap7.drop 0).take 2 = ["ורבא", "אמר"]) else
  false

theorem twoClocks (a v : Bool) :
    (inPassage «rava» = true ∧
     (context34ap8.drop 3).take 3 = ["לרבות", "עצים", "ולבונה"] ∧
     (context34ap9.drop 3).take 3 = ["כגון", "שקדשו", "בכלי"] ∧
     (words.drop 1).take 6 = ["כל", "שיש", "לו", "מתירים", "משקרבו", "מתיריו"]) ∧
    (onset true a v ≠ onset false a v ↔ a ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

theorem noFurtherRite (h v : Bool) :
    ((context34ap9.drop 3).take 3 = ["כגון", "שקדשו", "בכלי"] ∧
     (words.drop 7).take 6 = ["כל", "שאין", "לו", "מתירין", "משקדש", "בכלי"]) ∧
    (onset h false v ≠ onset h true v ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases v <;> decide

end Talmud.WhenThePermittingRiteIsAbsent

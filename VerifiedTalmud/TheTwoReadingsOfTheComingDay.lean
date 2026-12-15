import VerifiedTalmud.Catalog
/-! 4a:1–2. Order the two images as interpreted for this world and the world to come. The gloss adds delight to healing. Its two effects are disjoint from the losses assigned to the first group. -/
namespace Talmud.TheTwoReadingsOfTheComingDay
open Catalog

def paragraph1 : List String := ["בה", "דכתיב", "(מלאכי", "ג,", "יט)", "[כי]", "הנה", "היום", "בא", "בוער", "כתנור", "והיו", "כל", "זדים", "וכל", "עושה", "רשעה", "קש", "ולהט", "אותם", "היום", "הבא", "אמר", "ה'", "צבאות", "אשר", "לא", "יעזוב", "להם", "שורש", "וענף", "לא", "שורש", "בעולם", "הזה", "ולא", "ענף", "לעולם", "הבא"]
def paragraph2 : List String := ["צדיקים", "מתרפאין", "בה", "דכתיב", "(מלאכי", "ג,", "כ)", "וזרחה", "לכם", "יראי", "שמי", "שמש", "צדקה", "ומרפא", "בכנפיה", "וגו'", "ולא", "עוד", "אלא", "שמתעדנין", "בה", "שנאמר", "(מלאכי", "ג,", "כ)", "ויצאתם", "ופשתם", "כעגלי", "מרבק"]

def words : List String := paragraph1 ++ paragraph2
inductive Effect where | rootLost | branchLost | healing | delight deriving DecidableEq
open Effect
abbrev described (righteous : Bool) := if righteous then [healing,delight] else [rootLost,branchLost]

def inPassage (p : Person) : Bool :=
  if p = «malachi» then decide ((words.drop 2).take 1 = ["(מלאכי"]) else
  false

theorem textualCase  :
    (inPassage «malachi» = true ∧
     (words.drop 25).take 6 = ["אשר", "לא", "יעזוב", "להם", "שורש", "וענף"] ∧
     (words.drop 31).take 8 = ["לא", "שורש", "בעולם", "הזה", "ולא", "ענף", "לעולם", "הבא"]) ∧
    ((described false).head? = some rootLost ∧ (described false).getLast? = some branchLost) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Effect) :
    (inPassage «malachi» = true ∧
     (words.drop 39).take 3 = ["צדיקים", "מתרפאין", "בה"] ∧
     (words.drop 55).take 5 = ["ולא", "עוד", "אלא", "שמתעדנין", "בה"]) ∧
    ((e ∈ described true ↔ e = healing ∨ e = delight) ∧ (e ∈ described true → e ∉ described false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheTwoReadingsOfTheComingDay

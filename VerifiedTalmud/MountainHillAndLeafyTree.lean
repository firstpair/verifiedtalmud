import VerifiedTalmud.Catalog
/-! 45b:5–6. A high mountain, an elevated hill and a leafy tree: one each makes three. דאר"ע is read as Rabbi Akiva, as the English has it. The first flag marks a tree planted from the outset for idolatry, the second that it was worshipped only after being planted; for the Rabbis only the first is forbidden, so a tree planted and later worshipped stays permitted. -/
namespace Talmud.MountainHillAndLeafyTree
open Catalog

def paragraph5 : List String := ["אלא", "תחת", "כל", "עץ", "רענן", "ל\"ל", "ההוא", "לכדר\"ע", "הוא", "דאתא", "דאר\"ע", "אני", "אובין", "ואדון", "לפניך", "כל", "מקום", "שאתה", "מוצא", "הר", "גבוה", "וגבעה", "נשאה", "ועץ", "רענן", "דע", "שיש", "שם", "עבודת", "כוכבים"]
def paragraph6 : List String := ["ורבנן", "האי", "ואשריהם", "תשרפון", "באש", "מאי", "עבדי", "ליה", "מיבעי", "ליה", "לאילן", "שנטעו", "מתחילה", "לכך"]

def words : List String := paragraph5 ++ paragraph6
abbrev idolSigns (mountain hill tree : Nat) := mountain + hill + tree
abbrev treeForbiddenRabbis (plantedForIdol worshippedLater : Bool) := plantedForIdol && !worshippedLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["דאר\"ע"]) else
  false

theorem textualCase (m h t : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 6 = ["הר", "גבוה", "וגבעה", "נשאה", "ועץ", "רענן"]) ∧
    (m = 1 → h = 1 → t = 1 → idolSigns m h t = 3) := by
  refine ⟨by decide, ?_⟩
  unfold idolSigns
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 40).take 4 = ["לאילן", "שנטעו", "מתחילה", "לכך"]) ∧
    (treeForbiddenRabbis p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MountainHillAndLeafyTree

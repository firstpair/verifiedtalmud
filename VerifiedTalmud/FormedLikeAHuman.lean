import VerifiedTalmud.Catalog
/-! 22b:12–15. Rav Yehuda in the name of Shmuel explains that the verb of forming is said of animals as of man. The first flag marks a creature of which forming is said and the second one of which only creating is said, like the sea monsters. The first flag marks forming said of the source and the second forming said of the target. One may compare forming with forming, not creating with forming. -/
namespace Talmud.FormedLikeAHuman
open Catalog

def paragraph12 : List String := ["המפלת", "כמין", "בהמה", "[וכו']"]
def paragraph13 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מ\"ט", "דר'", "מאיר", "הואיל", "ונאמרה", "בו", "יצירה", "כאדם"]
def paragraph14 : List String := ["אלא", "מעתה", "המפלת", "דמות", "תנין", "תהא", "אמו", "טמאה", "לידה", "הואיל", "ונאמר", "בו", "יצירה", "כאדם", "שנאמר", "(בראשית", "א,", "כא)", "ויברא", "אלהים", "את", "התנינים", "הגדולים"]
def paragraph15 : List String := ["אמרי", "דנין", "יצירה", "מיצירה", "ואין", "דנין", "בריאה", "מיצירה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev motherImpure (formedWord createdOnly : Bool) := formedWord && !createdOnly
abbrev comparable (sourceFormed targetFormed : Bool) := sourceFormed && targetFormed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["הואיל", "ונאמרה", "בו", "יצירה", "כאדם"]) ∧
    (motherImpure true false = true ∧ motherImpure f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 7 = ["דנין", "יצירה", "מיצירה", "ואין", "דנין", "בריאה", "מיצירה"]) ∧
    (comparable s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.FormedLikeAHuman

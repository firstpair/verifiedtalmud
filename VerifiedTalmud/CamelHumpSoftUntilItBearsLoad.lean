import VerifiedTalmud.Catalog
/-! 122a:17–18. Ulla reports Rabbi Yehoshua ben Levi: as long as it has not carried a load. The first flag marks reaching the age to carry, the second actually carrying. Only the clear case is decided; the mixed cases are left unresolved (teiku). Rabbi Yirmeya asks about a camel old enough to carry that has not carried; Abaye asks about one too young that has carried. -/
namespace Talmud.CamelHumpSoftUntilItBearsLoad
open Catalog

def paragraph17 : List String := ["עור", "חטרת", "של", "גמל", "הרכה:", "וכמה", "גמל", "הרכה", "אמר", "עולא", "א\"ר", "יהושע", "בן", "לוי", "כל", "זמן", "שלא", "טענה"]
def paragraph18 : List String := ["בעי", "ר'", "ירמיה", "הגיע", "זמנה", "לטעון", "ולא", "טענה", "מהו", "בעי", "אביי", "לא", "הגיע", "זמנה", "לטעון", "וטענה", "מהו", "תיקו"]

def words : List String := paragraph17 ++ paragraph18
abbrev soft (reachedAge carried : Bool) := !reachedAge && !carried
def asker (timeArrived : Bool) : Person := if timeArrived then «rabbi-yirmeyah» else «abaye»

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 8).take 3 = ["אמר", "עולא", "א\"ר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 11).take 4 = ["יהושע", "בן", "לוי", "כל"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 18).take 3 = ["בעי", "ר'", "ירמיה"]) else
  if p = «abaye» then decide ((words.drop 27).take 2 = ["בעי", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 4 = ["כל", "זמן", "שלא", "טענה"]) ∧
    (soft false false = true ∧ soft r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 18 = ["בעי", "ר'", "ירמיה", "הגיע", "זמנה", "לטעון", "ולא", "טענה", "מהו", "בעי", "אביי", "לא", "הגיע", "זמנה", "לטעון", "וטענה", "מהו", "תיקו"]) ∧
    (asker true = «rabbi-yirmeyah» ∧ asker false = «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CamelHumpSoftUntilItBearsLoad

import VerifiedTalmud.Catalog
/-! 5a:23–24. Whoever appraises his ways merits to see the salvation of the Holy One, reading vesam as veshamם, appraising. The flags mark appraising one’s ways and the reading. Every day the student challenged Rabbi Yannai, but on the Festival Sabbath, when the public was present, he did not. The flags mark the Festival Sabbath and a study session. -/
namespace Talmud.AppraisingOnesWays
open Catalog

def paragraph23 : List String := ["אריב\"ל", "כל", "השם", "אורחותיו", "זוכה", "ורואה", "בישועתו", "של", "הקדוש", "ברוך", "הוא", "שנאמר", "ושם", "דרך", "אל", "תקרי", "ושם", "אלא", "ושם", "דרך", "אראנו", "בישע", "אלהים"]
def paragraph24 : List String := ["רבי", "ינאי", "הוה", "ליה", "ההוא", "תלמידא", "דכל", "יומא", "הוה", "מקשי", "ליה", "בשבתא", "דריגלא", "לא", "הוה", "מקשי", "ליה"]

def words : List String := paragraph23 ++ paragraph24
abbrev seesSalvation (appraisesWays readsVeSam : Bool) : Bool := appraisesWays && readsVeSam
abbrev challenges (festivalShabbat studying : Bool) : Bool := studying && !festivalShabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 1 = ["אריב\"ל"]) else
  if p = «rabbi-yannai» then decide ((words.drop 23).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 1).take 6 = ["כל", "השם", "אורחותיו", "זוכה", "ורואה", "בישועתו"]) ∧
    (seesSalvation true true = true ∧ seesSalvation false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 34).take 6 = ["בשבתא", "דריגלא", "לא", "הוה", "מקשי", "ליה"]) ∧
    (challenges true true = false ∧ challenges false true = true ∧ challenges f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AppraisingOnesWays

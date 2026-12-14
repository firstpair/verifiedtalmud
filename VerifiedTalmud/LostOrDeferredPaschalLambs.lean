import VerifiedTalmud.Catalog
/-! 97a:4–6. The first flag marks a sin offering, the second that its year has passed. Reish Lakish says it is treated as standing in a cemetery and is left to graze; Rav Yosef raises it against Shmuel’s principle. The first flag marks a lost lamb, the second one deferred. Shmuel’s principle was stated of lost lambs, not deferred ones. -/
namespace Talmud.LostOrDeferredPaschalLambs
open Catalog

def paragraph4 : List String := ["מתקיף", "לה", "רב", "יוסף", "וכללא", "הוא", "והרי", "חטאת", "שעברה", "שנתה", "דלרעיה", "אזלא", "דא\"ר", "שמעון", "בן", "לקיש", "חטאת", "שעברה", "שנתה", "רואין", "אותה", "כאילו", "היא", "עומדת", "בבית", "הקברות", "ורועה"]
def paragraph5 : List String := ["ואילו", "בפסח", "כי", "האי", "גוונא", "קרב", "שלמים", "דתניא", "כשב", "לרבות", "את", "הפסח", "לאליה", "כשהוא", "אומר", "אם", "כשב", "לרבות", "את", "הפסח", "שעברה", "שנתו", "ושלמים", "הבאין", "מחמת", "פסח", "לכל", "מצות", "שלמים", "שטעונים", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק", "כשהוא", "אומר", "אם", "עז", "הפסיק", "הענין", "לימד", "על", "העז", "שאין", "טעון", "אליה"]
def paragraph6 : List String := ["א\"ל", "כי", "קאמר", "שמואל", "באבודין", "בדחויין", "לא", "אמר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev grazes (sinOffering yearPassed : Bool) : Bool := sinOffering && yearPassed
abbrev shmuelRule (lost deferred : Bool) : Bool := lost && !deferred

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["רב", "יוסף", "וכללא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 4 = ["שמעון", "בן", "לקיש", "חטאת"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 75).take 3 = ["כי", "קאמר", "שמואל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 11 = ["חטאת", "שעברה", "שנתה", "רואין", "אותה", "כאילו", "היא", "עומדת", "בבית", "הקברות", "ורועה"]) ∧
    (grazes true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 78).take 4 = ["באבודין", "בדחויין", "לא", "אמר"]) ∧
    (shmuelRule true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LostOrDeferredPaschalLambs

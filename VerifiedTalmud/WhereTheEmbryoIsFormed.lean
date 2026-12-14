import VerifiedTalmud.Catalog
/-! 45b:16–17. Points are numbered: 0 the head, 1 the navel, 2 the nose. The first tanna says the embryo is formed from the head, Abba Shaul from the navel. The Gemara says Abba Shaul spoke only of formation; as to life, all agree it is in the nose, whoever’s view is followed. -/
namespace Talmud.WhereTheEmbryoIsFormed
open Catalog

def paragraph16 : List String := ["לימא", "כי", "הני", "תנאי", "מהיכן", "הולד", "נוצר", "מראשו", "וכן", "הוא", "אומר", "(תהלים", "עא,", "ו)", "ממעי", "אמי", "אתה", "גוזי", "ואומר", "(ירמיהו", "ז,", "כט)", "גזי", "נזרך", "והשליכי", "וגו'", "אבא", "שאול", "אומר", "מטיבורו", "ומשלח", "שרשו", "אילך", "ואילך"]
def paragraph17 : List String := ["אפילו", "תימא", "אבא", "שאול", "ע\"כ", "לא", "קאמר", "אבא", "שאול", "אלא", "לענין", "יצירה", "דכי", "מיתצר", "ולד", "ממציעתיה", "מיתצר", "אבל", "לענין", "חיותא", "דכולי", "עלמא", "באפיה", "הוא", "דכתיב", "(בראשית", "ז,", "כב)", "כל", "אשר", "נשמת", "רוח", "חיים", "באפיו", "וגו'"]

def words : List String := paragraph16 ++ paragraph17
abbrev origin (forFormation abbaShaulView : Bool) : Nat := if forFormation then (if abbaShaulView then 1 else 0) else 2

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 26).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 4).take 4 = ["מהיכן", "הולד", "נוצר", "מראשו"]) ∧
    (origin true false = 0 ∧ origin true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 51).take 6 = ["אבל", "לענין", "חיותא", "דכולי", "עלמא", "באפיה"]) ∧
    (origin false a = 2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhereTheEmbryoIsFormed

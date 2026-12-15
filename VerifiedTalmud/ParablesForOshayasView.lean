import VerifiedTalmud.Catalog
/-! 60b:18–20. Rabbi Yirmeya compares it to a child walking with an old man who runs ahead once they enter the city; Abaye compares it to a finger in the eye: tears come when it is removed. A nursing woman attributes it to one who is not nursing, and likewise for pregnant, old and virgin women; if both share the status, neither can. The flags mark the woman’s status and the other’s. -/
namespace Talmud.ParablesForOshayasView
open Catalog

def paragraph18 : List String := ["א\"ר", "ירמיה", "משל", "דר'", "אושעיא", "למה", "הדבר", "דומה", "לילד", "וזקן", "שהיו", "מהלכין", "בדרך", "כל", "זמן", "שהיו", "בדרך", "ילד", "שוהא", "לבא", "נכנסו", "לעיר", "ילד", "ממהר", "לבא", "ואמר", "אביי", "משל", "דר'", "אושעיא", "למה", "הדבר", "דומה", "לאדם", "שנותן", "אצבע", "בעין", "כל", "זמן", "שאצבע", "בעין", "דמעה", "שוהא", "לבא", "נטל", "האצבע", "דמעה", "ממהרת", "לבא"]
def paragraph19 : List String := ["ותולות", "זו", "בזו", "ת\"ר", "כיצד", "תולות", "זו", "בזו", "עוברה", "ושאינה", "עוברה", "תולה", "עוברה", "בשאינה", "עוברה"]
def paragraph20 : List String := ["מניקה", "ושאינה", "מניקה", "תולה", "מניקה", "בשאינה", "מניקה", "זקנה", "ושאינה", "זקנה", "תולה", "זקנה", "בשאינה", "זקנה", "בתולה", "ושאינה", "בתולה", "תולה", "בתולה", "בשאינה", "בתולה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev parableBy (p : Person) : String := if p = «rabbi-yirmeyah» then "child and old man" else if p = «abaye» then "finger in the eye" else "none"
abbrev attributes (pregnantOrNursing otherIs : Bool) : Bool := pregnantOrNursing && !otherIs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["א\"ר", "ירמיה"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 2 = ["דר'", "אושעיא"]) else
  if p = «abaye» then decide ((words.drop 25).take 2 = ["ואמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 8 = ["משל", "דר'", "אושעיא", "למה", "הדבר", "דומה", "לילד", "וזקן"]) ∧
    (parableBy «rabbi-yirmeyah» = "child and old man" ∧ parableBy «abaye» = "finger in the eye") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 64).take 7 = ["מניקה", "ושאינה", "מניקה", "תולה", "מניקה", "בשאינה", "מניקה"]) ∧
    (attributes true o = !o ∧ attributes false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ParablesForOshayasView

import VerifiedTalmud.Catalog
/-! 23b:5–6. The baraita on the pillars of cloud and fire requires that she neither advance nor delay; without lateness, the time is proper exactly when it is not early. Loving Sages brings sons who are Sages; honoring them brings sons-in-law who are Sages. The model counts the scholars added to the family. -/
namespace Talmud.KindlingNeitherEarlyNorLate
open Catalog

def paragraph5 : List String := ["דביתהו", "דרב", "יוסף", "הות", "מאחרה", "ומדלקת", "לה", "אמר", "לה", "רב", "יוסף", "תניא", "(שמות", "יג,", "כב)", "לא", "ימיש", "עמוד", "הענן", "יומם", "ועמוד", "האש", "לילה", "מלמד", "שעמוד", "ענן", "משלים", "לעמוד", "האש", "ועמוד", "האש", "משלים", "לעמוד", "הענן", "סברה", "לאקדומה", "אמר", "לה", "ההוא", "סבא", "תנינא", "ובלבד", "שלא", "יקדים", "ושלא", "יאחר:"]
def paragraph6 : List String := ["אמר", "רבא", "דרחים", "רבנן", "הוו", "ליה", "בנין", "רבנן", "דמוקיר", "רבנן", "הוו", "ליה", "חתנוותא", "רבנן", "דדחיל", "מרבנן", "הוא", "גופיה", "הוי", "צורבא", "מרבנן", "ואי", "לאו", "בר", "הכי", "הוא", "משתמען", "מיליה", "כצורבא", "מרבנן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev properTime (early late : Bool) := !early && !late
abbrev scholarsInFamily (lovesSages honorsSages : Bool) : Nat := (if lovesSages then 1 else 0) + (if honorsSages then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["דרב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 46).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["תנינא", "ובלבד", "שלא", "יקדים", "ושלא"]) ∧
    (properTime e false = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 48).take 12 = ["דרחים", "רבנן", "הוו", "ליה", "בנין", "רבנן", "דמוקיר", "רבנן", "הוו", "ליה", "חתנוותא", "רבנן"]) ∧
    (scholarsInFamily true true = 2 ∧ scholarsInFamily l false ≤ 1) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.KindlingNeitherEarlyNorLate

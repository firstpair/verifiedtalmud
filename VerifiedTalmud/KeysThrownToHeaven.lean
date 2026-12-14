import VerifiedTalmud.Catalog
/-! 29a:16–17. The first flag marks faithful treasurers, the second that the Temple still stands. Having failed as treasurers, they could not keep the keys. The first flag marks going up to the roofs, the second death by the sword. The priests went up to the roof and died by falling into the fire, not by the sword. -/
namespace Talmud.KeysThrownToHeaven
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "משחרב", "הבית", "בראשונה", "נתקבצו", "כיתות", "כיתות", "של", "פרחי", "כהונה", "ומפתחות", "ההיכל", "בידן", "ועלו", "לגג", "ההיכל", "ואמרו", "לפניו", "רבונו", "של", "עולם", "הואיל", "ולא", "זכינו", "להיות", "גזברין", "נאמנים", "יהיו", "מפתחות", "מסורות", "לך", "וזרקום", "כלפי", "מעלה", "ויצתה", "כעין", "פיסת", "יד", "וקיבלתן", "מהם", "והם", "קפצו", "ונפלו", "לתוך", "האור"]
def paragraph17 : List String := ["ועליהן", "קונן", "ישעיהו", "הנביא", "(ישעיהו", "כב,", "א)", "משא", "גיא", "חזיון", "מה", "לך", "איפוא", "כי", "עלית", "כולך", "לגגות", "תשואות", "מלאה", "עיר", "הומיה", "קריה", "עליזה", "חלליך", "לא", "חללי", "חרב", "ולא", "מתי", "מלחמה", "אף", "בהקב\"ה", "נאמר", "(ישעיהו", "כב,", "ה)", "מקרקר", "קיר", "ושוע", "אל", "ההר:"]

def words : List String := paragraph16 ++ paragraph17
abbrev keepKeys (faithfulTreasurers templeStanding : Bool) : Bool := faithfulTreasurers && templeStanding
abbrev lamentFits (onRoofs slainBySword : Bool) : Bool := onRoofs && !slainBySword

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 46).take 3 = ["ועליהן", "קונן", "ישעיהו"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 22).take 6 = ["הואיל", "ולא", "זכינו", "להיות", "גזברין", "נאמנים"]) ∧
    (keepKeys false t = false ∧ keepKeys true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 59).take 4 = ["כי", "עלית", "כולך", "לגגות"]) ∧
    (lamentFits true false = true ∧ lamentFits r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.KeysThrownToHeaven

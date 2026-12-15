import VerifiedTalmud.Catalog
/-! 72a:1–2. The flags mark a tarteimar of meat and half a log of Italian wine. Both are needed. The first flag marks that he is innocent now, the second that he would end guilty. The Torah reached his end: better he die innocent than guilty. -/
namespace Talmud.BetterToDieInnocent
open Catalog

def paragraph1 : List String := ["גמ׳", "תניא", "רבי", "יוסי", "הגלילי", "אומר", "וכי", "מפני", "שאכל", "זה", "תרטימר", "בשר", "ושתה", "חצי", "לוג", "יין", "האיטלקי", "אמרה", "תורה", "יצא", "לבית", "דין", "ליסקל", "אלא", "הגיעה", "תורה", "לסוף", "דעתו", "של", "בן", "סורר", "ומורה", "שסוף", "מגמר", "נכסי", "אביו", "ומבקש", "למודו", "ואינו", "מוצא", "ויוצא", "לפרשת", "דרכים", "ומלסטם", "את", "הבריות"]
def paragraph2 : List String := ["אמרה", "תורה", "ימות", "זכאי", "ואל", "ימות", "חייב", "שמיתתן", "של", "רשעים", "הנאה", "להם", "והנאה", "לעולם", "ולצדיקים", "רע", "להם", "ורע", "לעולם", "שינה", "ויין", "לרשעים", "הנאה", "להם", "והנאה", "לעולם", "לצדיקים", "רע", "להם", "ורע", "לעולם", "שקט", "לרשעים", "רע", "להם", "ורע", "לעולם", "ולצדיקים", "הנאה", "להם", "והנאה", "לעולם", "פיזור", "לרשעים", "הנאה", "להם", "והנאה", "לעולם", "ולצדיקים", "רע", "להם", "ורע", "לעולם:"]

def words : List String := paragraph1 ++ paragraph2
abbrev rebellious (meat wine : Bool) : Bool := meat && wine
abbrev betterDie (innocentNow guiltyLater : Bool) : Bool := innocentNow && guiltyLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 10).take 7 = ["תרטימר", "בשר", "ושתה", "חצי", "לוג", "יין", "האיטלקי"]) ∧
    (rebellious m w = true ↔ m = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (i g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 48).take 5 = ["ימות", "זכאי", "ואל", "ימות", "חייב"]) ∧
    (betterDie i g = true ↔ i = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases g <;> decide

end Talmud.BetterToDieInnocent

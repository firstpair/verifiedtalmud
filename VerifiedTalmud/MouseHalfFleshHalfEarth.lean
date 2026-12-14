import VerifiedTalmud.Catalog
/-! 126b:16–17. The first flag marks touching the flesh, the second that the flesh has developed along the whole length of the mouse; only both make him impure. Rabbi Yehuda of the mishna is taken as Rabbi Yehuda bar Il’ai. The flag marks teaching it on the first clause, the number the clause (2 for the latter); whoever teaches it on the first clause applies it all the more to the latter. -/
namespace Talmud.MouseHalfFleshHalfEarth
open Catalog

def paragraph16 : List String := ["עכבר", "שחציו", "[וכו']:", "אמר", "רבי", "יהושע", "בן", "לוי", "והוא", "שהשריץ", "על", "פני", "כולו", "איכא", "דמתני", "לה", "אסיפא", "רבי", "יהודה", "אומר", "אף", "הנוגע", "באדמה", "שכנגד", "בשר", "טמא", "אמר", "ר'", "יהושע", "בן", "לוי", "והוא", "שהשריץ", "על", "פני", "כולו"]
def paragraph17 : List String := ["מאן", "דמתני", "לה", "ארישא", "כל", "שכן", "אסיפא", "ומאן", "דמתני", "לה", "אסיפא", "אבל", "רישא", "אע\"ג", "דלא", "השריץ"]

def words : List String := paragraph16 ++ paragraph17
abbrev impure (touchesFlesh fullLength : Bool) := touchesFlesh && fullLength
abbrev appliesToFirstClause (taughtOnFirst : Bool) (clause : Nat) : Bool := taughtOnFirst || clause == 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 3).take 5 = ["אמר", "רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 5 = ["והוא", "שהשריץ", "על", "פני", "כולו"]) ∧
    (impure true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 7 = ["מאן", "דמתני", "לה", "ארישא", "כל", "שכן", "אסיפא"]) ∧
    (appliesToFirstClause t 2 = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MouseHalfFleshHalfEarth

import VerifiedTalmud.Catalog
/-! 37b:3–4. The first flag marks an oven as against a pot; the second marks the Sages’ view. The first flag marks one tanna teaching both disputes and the second that the positions are reversed. The ruling is given to Rav Yehuda in Shmuel’s name and, by another version, to Rabbi Yehoshua ben Levi; both are linked as named. The Rabbi Yehuda of the same line is not linked. -/
namespace Talmud.BoiledAndScaldedDoughForHalla
open Catalog

def paragraph3 : List String := ["ר'", "ישמעאל", "ב\"ר", "יוסי", "אומר", "משום", "אביו", "זה", "וזה", "לפטור", "ואמרי", "לה", "זה", "וזה", "לחיוב", "וחכמים", "אומרים", "אחד", "זה", "ואחד", "זה", "עשאן", "באילפס", "פטור", "בתנור", "חייב"]
def paragraph4 : List String := ["ותנא", "קמא", "מאי", "שנא", "המעיסה", "ומאי", "שנא", "חליטה", "אמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "א\"ר", "יהודה", "ואיתימא", "ר'", "יהושע", "בן", "לוי", "כמחלוקת", "בזו", "כך", "מחלוקת", "בזו", "ותברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]

def words : List String := paragraph3 ++ paragraph4
abbrev exempt (inOven sagesView : Bool) := sagesView && !inOven
abbrev consistentTanna (taughtBoth reversed : Bool) := !(taughtBoth && reversed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 1).take 3 = ["ישמעאל", "ב\"ר", "יוסי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 34).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 36).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 44).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 21).take 5 = ["עשאן", "באילפס", "פטור", "בתנור", "חייב"]) ∧
    (exempt o true = !o ∧ exempt o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 52).take 7 = ["ותברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]) ∧
    (consistentTanna true r = !r ∧ consistentTanna false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BoiledAndScaldedDoughForHalla

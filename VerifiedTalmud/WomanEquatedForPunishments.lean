import VerifiedTalmud.Catalog
/-! 2b:3–4. He does not expound it, so he needs another source; the other tanna’s name is abbreviated and not linked. Rav Yehuda in Rav’s name, and the school of Rabbi Yishmael, teach that the verse equates a woman with a man for all punishments. -/
namespace Talmud.WomanEquatedForPunishments
open Catalog

def paragraph3 : List String := ["ולר\"מ", "אשה", "מנא", "ליה", "נפקא", "ליה", "מואם", "ורבי", "יהודה", "ואם", "לא", "דריש"]
def paragraph4 : List String := ["ובין", "ר\"מ", "ובין", "ר'", "יהודה", "טעמא", "דרבי", "קרא", "לאשה", "הא", "לא", "רבייה", "קרא", "ה\"א", "כי", "עבדא", "תמורה", "לא", "לקיא", "והאמר", "רב", "יהודה", "אמר", "רב", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "(במדבר", "ה,", "ו)", "איש", "או", "אשה", "כי", "יעשו", "מכל", "חטאת", "האדם", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה"]

def words : List String := paragraph3 ++ paragraph4
abbrev derives (expoundsAnd otherSource : Bool) := expoundsAnd || otherSource
abbrev punished (isWoman equated : Bool) := !isWoman || equated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["ורבי", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 32).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 34).take 3 = ["אמר", "רב", "וכן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 40).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 5 = ["ורבי", "יהודה", "ואם", "לא", "דריש"]) ∧
    (derives false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (w e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 52).take 7 = ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה"]) ∧
    (punished w true = true ∧ (punished true e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

end Talmud.WomanEquatedForPunishments

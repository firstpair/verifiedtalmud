import VerifiedTalmud.Catalog
/-! 38b:2. Rabbi Yehoshua ben Levi’s sayings start at 38b:3: the Holy One desires the priestly blessing. Eight words. -/
namespace Talmud.MnemonicOfThePriestlyBlessing
open Catalog

def words : List String := ["(סימן", "מתאו\"ה", "לברכ\"ה", "דוכ\"ן", "בעבוד\"ה", "כו\"ס", "מכי\"ר", "נהנ\"ה", "בעגל\"ה)"]

def context38bp3 : List String := ["אמר", "ר'", "יהושע", "בן", "לוי", "מנין", "שהקב\"ה", "מתאוה", "לברכת", "כהנים", "שנאמר", "(במדבר", "ו,", "כז)", "ושמו", "את", "שמי", "על", "בני", "ישראל", "ואני", "אברכם", "ואמר", "רבי", "יהושע", "בן", "לוי", "כל", "כהן", "שמברך", "מתברך", "ושאינו", "מברך", "אין", "מתברך", "שנאמר", "(בראשית", "יב,", "ג)", "ואברכה", "מברכיך"]
abbrev keys2478 : List String := ["desires","blessing","platform","service","cup","recognize","benefits","heifer"]
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((context38bp3.drop 0).take 5 = ["אמר", "ר'", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 3 = ["(סימן", "מתאו\"ה", "לברכ\"ה"]) ∧
    (keys2478.take 2 = ["desires","blessing"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 4).take 5 = ["בעבוד\"ה", "כו\"ס", "מכי\"ר", "נהנ\"ה", "בעגל\"ה)"]) ∧
    (keys2478.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicOfThePriestlyBlessing

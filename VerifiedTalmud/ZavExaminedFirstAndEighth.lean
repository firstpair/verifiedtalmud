import VerifiedTalmud.Catalog
/-! 69a:3–4. Found pure both times, they have only the eighth: flags say the first-day examination counts, the eighth-day examination was clean; the number is the days credited. Not Rabbi Eliezer and Rabbi Yehoshua but Rabbi Yehoshua and Rabbi Akiva: for Rabbi Eliezer, as Rav reads him, the first-day examination would also count. -/
namespace Talmud.ZavExaminedFirstAndEighth
open Catalog

def paragraph3 : List String := ["מיתיבי", "ושוין", "בזב", "ובזבה", "שבדקו", "עצמן", "יום", "ראשון", "ויום", "שמיני", "ומצאו", "טהור", "שאין", "להם", "אלא", "שמיני", "בלבד", "מאן", "שוין", "לאו", "רבי", "אליעזר", "ורבי", "יהושע"]
def paragraph4 : List String := ["לא", "ר'", "יהושע", "ור'", "עקיבא"]

def words : List String := paragraph3 ++ paragraph4
abbrev counted (countsFirstDay eighth : Bool) : Nat := (if countsFirstDay then 1 else 0) + (if eighth then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 20).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 22).take 2 = ["ורבי", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 28).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 7 = ["ומצאו", "טהור", "שאין", "להם", "אלא", "שמיני", "בלבד"]) ∧
    (counted false true = 1 ∧ counted false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 5 = ["לא", "ר'", "יהושע", "ור'", "עקיבא"]) ∧
    (counted false true = 1 ∧ counted true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavExaminedFirstAndEighth

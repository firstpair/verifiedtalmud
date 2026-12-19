import VerifiedTalmud.Catalog
import VerifiedTalmud.RichLeperWithPoorOffering
/-! 41a:15. Ḥaga’s question names Rabbi Yoshiya here. Its restatement at 41b:5 names Hoshaya. Keritot 28a:22 has Oshaya with an initial alef. Verify the shared wording around the substitution and keep both spellings. On the reported view the lesser offering can suffice. Read the later statement as made at purchase, a recognized moment of designation alongside performance. The addition matters to this test exactly when there was no performance at that time. -/
namespace Talmud.HaggasAttributionInYoma
open Catalog

def words : List String := ["ולר'", "חגא", "א\"ר", "יאשיה", "דאמר", "יצא"]

def context41ap15 : List String := ["ולר'", "חגא", "א\"ר", "יאשיה", "דאמר", "יצא"]
def context41bp5 : List String := ["גופא", "א\"ר", "אלעזר", "א\"ר", "הושעיא", "מטמא", "מקדש", "עשיר", "והביא", "קרבן", "עני", "לא", "יצא", "ורבי", "חגא", "א\"ר", "הושעיא", "יצא"]
def context41bp1 : List String := ["מאי", "איכא", "למימר", "לא", "תימא", "ואח\"כ", "אמר", "אלא", "אימא", "ואחר", "כך", "לקח", "ואמר"]
abbrev parallel := Talmud.RichLeperWithPoorOffering.paragraph22
def fixedAt (taking performing : Bool) := taking || performing
def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((context41ap15.drop 0).take 2 = ["ולר'", "חגא"]) else
  if p = «rabbi-yoshiah» then decide ((context41ap15.drop 2).take 2 = ["א\"ר", "יאשיה"]) else
  if p = «rabbi-oshaya» then decide ((context41bp5.drop 15).take 2 = ["א\"ר", "הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 4).take 2 = ["דאמר", "יצא"]) ∧
    (((context41bp1.drop 0).take 13 = ["מאי", "איכא", "למימר", "לא", "תימא", "ואח\"כ", "אמר", "אלא", "אימא", "ואחר", "כך", "לקח", "ואמר"] ∧ (context41bp5.drop 13).take 5 = ["ורבי", "חגא", "א\"ר", "הושעיא", "יצא"]) ∧ (words.take 3 = parallel.take 3 ∧ words[3]? = some "יאשיה" ∧ parallel[3]? = some "אושעיא" ∧ words.drop 4 = (parallel.drop 4).take 2 ∧ context41bp5[context41bp5.length-2]? = some "הושעיא")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (act : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 4).take 2 = ["דאמר", "יצא"]) ∧
    (((context41bp1.drop 0).take 13 = ["מאי", "איכא", "למימר", "לא", "תימא", "ואח\"כ", "אמר", "אלא", "אימא", "ואחר", "כך", "לקח", "ואמר"] ∧ (context41bp5.drop 13).take 5 = ["ורבי", "חגא", "א\"ר", "הושעיא", "יצא"]) ∧ (fixedAt true act ≠ fixedAt false act ↔ act = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases act <;> decide

end Talmud.HaggasAttributionInYoma

import VerifiedTalmud.Catalog
/-! 174a:5–7. The first flag marks the word lend, the second the word for an unconditional guarantor. For Rabbi Yitzḥak only the guarantor’s word decides: the language of an unconditional guarantee makes one, whether he said lend or give. The first flag marks the word lend, the second the word for an ordinary guarantor. Rav Ḥisda: every phrasing is an unconditional guarantee except “lend him and I am a guarantor”. -/
namespace Talmud.LendAndIAmGuarantor
open Catalog

def paragraph5 : List String := ["איבעיא", "להו", "הלוהו", "ואני", "קבלן", "תן", "לו", "ואני", "ערב", "מאי"]
def paragraph6 : List String := ["אמר", "ר'", "יצחק", "לשון", "ערבות", "ערבות", "לשון", "קבלנות", "קבלנות"]
def paragraph7 : List String := ["רב", "חסדא", "אמר", "כולן", "לשון", "קבלנות", "הן", "בר", "מהלוהו", "ואני", "ערב"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev qablanutYitzhak (lendWord qablanWord : Bool) := qablanWord || (lendWord && qablanWord)
abbrev qablanutHisda (lendWord arevWord : Bool) := !(lendWord && arevWord)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 10).take 3 = ["אמר", "ר'", "יצחק"]) else
  if p = «rav-chisda» then decide ((words.drop 19).take 3 = ["רב", "חסדא", "אמר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 6 = ["לשון", "ערבות", "ערבות", "לשון", "קבלנות", "קבלנות"]) ∧
    (qablanutYitzhak l true = true ∧ qablanutYitzhak l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 22).take 8 = ["כולן", "לשון", "קבלנות", "הן", "בר", "מהלוהו", "ואני", "ערב"]) ∧
    (qablanutHisda true true = false ∧ qablanutHisda false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LendAndIAmGuarantor

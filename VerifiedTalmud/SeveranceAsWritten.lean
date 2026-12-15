import VerifiedTalmud.Catalog
/-! 17b:2–3. The first tanna reads “you shall surely grant” as applying in any case, with “as He blessed you” fixing the amount. The first flag marks the literal reading, the second a house blessed through the slave. Rabbi Elazar ben Azarya reads the verse as written: a gift only if the house was blessed through him; the doubled verb is ordinary speech. -/
namespace Talmud.SeveranceAsWritten
open Catalog

def paragraph2 : List String := ["ת\"ר", "(דברים", "טו,", "יד)", "אשר", "ברכך", "ה'", "אלהיך", "יכול", "נתברך", "בית", "בגללו", "מעניקים", "לו", "לא", "נתברך", "בית", "בגללו", "אין", "מעניקים", "לו", "ת\"ל", "(דברים", "טו,", "יד)", "הענק", "תעניק", "מכל", "מקום", "אם", "כן", "מה", "ת\"ל", "אשר", "ברכך", "הכל", "לפי", "ברכה", "תן", "לו"]
def paragraph3 : List String := ["ר'", "אלעזר", "בן", "עזריה", "אומר", "דברים", "ככתבן", "נתברך", "בית", "בגללו", "מעניקים", "לו", "לא", "נתברך", "בית", "בגללו", "אין", "מעניקים", "לו", "א\"כ", "מה", "ת\"ל", "הענק", "תעניק", "דברה", "תורה", "כלשון", "בני", "אדם:"]

def words : List String := paragraph2 ++ paragraph3
abbrev grants (literal blessed : Bool) : Bool := !literal || blessed
abbrev literalReader (p : Person) : Bool := decide (p = «rabbi-elazar-b-azaryah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 40).take 4 = ["ר'", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 35).take 5 = ["הכל", "לפי", "ברכה", "תן", "לו"]) ∧
    (grants false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 64).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם:"]) ∧
    (grants (literalReader «rabbi-elazar-b-azaryah») b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SeveranceAsWritten

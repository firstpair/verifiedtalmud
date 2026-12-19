import VerifiedTalmud.Catalog
/-! 6a:17. For Sinai and the Tent of Meeting compare what has been taught by that point. Rabbi Yishmael locates details at the Tent. Rabbi Akiva includes them already at Sinai and reports subsequent repetitions. Abaye’s grouping leads to the question on 6b. If the same daily offering always required the later details, their absence at the first stage creates a difficulty. This does not resolve the later debate. -/
namespace Talmud.SinaiAndThePlaceOfTheDetails
open Catalog

def words : List String := ["בית", "שמאי", "הא", "דאמרן", "ר'", "ישמעאל", "דתניא", "ר'", "ישמעאל", "אומר", "כללות", "נאמרו", "בסיני"]

def context6ap17 : List String := ["בית", "שמאי", "הא", "דאמרן", "ר'", "ישמעאל", "דתניא", "ר'", "ישמעאל", "אומר", "כללות", "נאמרו", "בסיני"]
def context6bp1 : List String := ["ופרטות", "באהל", "מועד", "ור'", "עקיבא", "אומר", "כללות", "ופרטות", "נאמרו", "בסיני", "ונשנו", "באהל", "מועד", "ונשתלשו", "בערבות", "מואב", "ואי", "סלקא", "דעתך", "עולה", "שהקריבו", "ישראל", "במדבר", "עולת", "תמיד", "הואי"]
def context6ap16 : List String := ["אמר", "אביי", "בית", "שמאי", "ורבי", "אלעזר", "ור'", "ישמעאל", "כולהו", "סבירא", "להו", "עולה", "שהקריבו", "ישראל", "במדבר", "עולת", "ראייה", "הואי", "ובית", "הלל", "ורבי", "עקיבא", "ור'", "יוסי", "הגלילי", "כולהו", "סבירא", "להו", "עולה", "שהקריבו", "ישראל", "במדבר", "עולת", "תמיד", "הואי"]
def context6bp2 : List String := ["מי", "איכא", "מידי", "דמעיקרא", "לא", "בעי", "הפשט", "וניתוח", "ולבסוף", "בעי", "הפשט", "וניתוח"]
def known (atSinai details akiva : Bool) := !atSinai || !details || akiva
def consistentRule (early late : Bool) := early == late
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context6ap17.drop 4).take 2 = ["ר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((context6bp1.drop 3).take 2 = ["ור'", "עקיבא"]) else
  if p = «abaye» then decide ((context6ap16.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (sinai details : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 6 = ["ר'", "ישמעאל", "אומר", "כללות", "נאמרו", "בסיני"]) ∧
    (((context6bp1.drop 0).take 3 = ["ופרטות", "באהל", "מועד"] ∧ (context6bp1.drop 6).take 10 = ["כללות", "ופרטות", "נאמרו", "בסיני", "ונשנו", "באהל", "מועד", "ונשתלשו", "בערבות", "מואב"]) ∧ (known sinai details true ≠ known sinai details false ↔ sinai = true ∧ details = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sinai <;> cases details <;> decide

theorem consequence (akiva : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["בית", "שמאי", "הא", "דאמרן"] ∧
     (words.drop 10).take 3 = ["כללות", "נאמרו", "בסיני"]) ∧
    (((context6bp1.drop 0).take 3 = ["ופרטות", "באהל", "מועד"] ∧ (context6bp1.drop 6).take 10 = ["כללות", "ופרטות", "נאמרו", "בסיני", "ונשנו", "באהל", "מועד", "ונשתלשו", "בערבות", "מואב"] ∧ (context6bp2.drop 0).take 12 = ["מי", "איכא", "מידי", "דמעיקרא", "לא", "בעי", "הפשט", "וניתוח", "ולבסוף", "בעי", "הפשט", "וניתוח"]) ∧ (consistentRule (known true true akiva) (known false true akiva) = true ↔ akiva = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases akiva <;> decide

end Talmud.SinaiAndThePlaceOfTheDetails

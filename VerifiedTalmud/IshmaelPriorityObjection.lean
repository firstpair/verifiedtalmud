import VerifiedTalmud.Catalog
/-! 8a:22. Taking the command against idolatry as first at Sinai does not give it absolute priority if earlier commands were received at Marah. In the two-stage chronology, first place at Sinai and the absence of earlier commands at Marah would both be required. The continuation is 8b:1. -/
namespace Talmud.IshmaelPriorityObjection
open Catalog

def words : List String := ["דבי", "רבי", "ישמעאל", "תנא"]

def context8bp1 : List String := ["(במדבר", "טו,", "כג)", "למן", "היום", "אשר", "צוה", "ה'", "והלאה", "לדורותיכם", "איזו", "היא", "מצוה", "שהיא", "נאמרה", "בתחלה", "הוי", "אומר", "זו", "עבודת", "כוכבים", "והא", "אמר", "מר", "עשר", "מצות", "נצטוו", "ישראל", "במרה", "(דכתי'", "(שמות", "טו,", "כו)", "והיה", "אם", "שמוע", "תשמע", "לקול", "ה'", "אלהיך)", "אלא", "מחוורתא", "כדשנינן", "מעיקרא:"]
def firstOverall (firstAtSinai priorAtMarah : Bool) : Bool := firstAtSinai && !priorAtMarah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["דבי", "רבי", "ישמעאל", "תנא"]) ∧
    ((context8bp1.drop 10).take 19 = ["איזו", "היא", "מצוה", "שהיא", "נאמרה", "בתחלה", "הוי", "אומר", "זו", "עבודת", "כוכבים", "והא", "אמר", "מר", "עשר", "מצות", "נצטוו", "ישראל", "במרה"] ∧ (firstOverall true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (firstAtSinai priorAtMarah : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["דבי", "רבי", "ישמעאל", "תנא"]) ∧
    ((context8bp1.drop 10).take 19 = ["איזו", "היא", "מצוה", "שהיא", "נאמרה", "בתחלה", "הוי", "אומר", "זו", "עבודת", "כוכבים", "והא", "אמר", "מר", "עשר", "מצות", "נצטוו", "ישראל", "במרה"] ∧ (firstOverall firstAtSinai priorAtMarah = true ↔ firstAtSinai = true ∧ priorAtMarah = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases firstAtSinai <;> cases priorAtMarah <;> decide

end Talmud.IshmaelPriorityObjection

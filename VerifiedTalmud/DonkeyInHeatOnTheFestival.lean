import VerifiedTalmud.Catalog
/-! 12a:8–9. The first flag marks a female in heat, the second that she is a donkey; ordinarily one may not. A she-donkey in heat may be mated so that she does not cool; other animals are only brought into the herd. -/
namespace Talmud.DonkeyInHeatOnTheFestival
open Catalog

def paragraph8 : List String := ["ת\"ר", "אין", "מרביעין", "בהמה", "בחולו", "של", "מועד", "כיוצא", "בו", "אין", "מרביעין", "בבכור", "ולא", "בפסולי", "המוקדשין"]
def paragraph9 : List String := ["תניא", "אידך", "אין", "מרביעין", "בהמה", "בחולו", "של", "מועד", "ר'", "יהודה", "אומר", "חמורה", "שתבעה", "מרביעין", "עליה", "זכר", "בשביל", "שלא", "תצטנן", "ושאר", "כל", "הבהמות", "מכניסין", "אותן", "לבקרות"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayBreed (inHeat donkey : Bool) : Bool := inHeat && donkey

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 6 = ["אין", "מרביעין", "בהמה", "בחולו", "של", "מועד"]) ∧
    (mayBreed false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["חמורה", "שתבעה", "מרביעין", "עליה", "זכר"]) ∧
    (mayBreed true true = true ∧ mayBreed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyInHeatOnTheFestival

import VerifiedTalmud.Catalog
/-! 90a:10–11. Rabbi Akiva permits divorce even if the husband found another woman more beautiful, reading כי as “or also”, one of its four senses that Reish Lakish lists. The first flag is a fault in her; the second another woman; the third Rabbi Akiva’s reading. Beit Shammai reads “because he found some unseemly matter in her”, so a fault in her is required; when there is such a fault, divorce is allowed in every view. -/
namespace Talmud.FoundAnotherWoman
open Catalog

def paragraph10 : List String := ["ר\"ע", "אומר", "אפי'", "מצא", "אחרת:", "במאי", "קא", "מיפלגי", "בדר\"ל", "דאמר", "ריש", "לקיש", "כי", "משמש", "בד'", "לשונות", "אי", "דלמא", "אלא", "דהא"]
def paragraph11 : List String := ["ב\"ש", "סברי", "[והיה", "אם", "לא", "תמצא", "חן", "בעיניו]", "כי", "מצא", "בה", "ערות", "דבר", "דהא", "מצא", "בה", "ערות", "דבר", "ור\"ע", "סבר", "כי", "מצא", "בה", "ערות", "דבר", "אי", "נמי", "מצא", "בה", "ערות", "דבר"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayDivorce (foundFault foundOther akivaView : Bool) := foundFault || (akivaView && foundOther)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ר\"ע", "אומר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 2 = ["אפי'", "מצא"]) ∧
    (mayDivorce false true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 33).take 5 = ["דהא", "מצא", "בה", "ערות", "דבר"]) ∧
    (mayDivorce true o a = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

end Talmud.FoundAnotherWoman

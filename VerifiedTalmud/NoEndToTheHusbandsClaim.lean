import VerifiedTalmud.Catalog
/-! 2b:24–26. Where the warning rests on the husband’s own word, as Rabbi Yosei bar Rabbi Yehuda holds, the matter has no end, since he may claim a warning he never gave. Flags: warning on his word, seclusion on his word. Not only for Rabbi Yosei bar Rabbi Yehuda but even for our mishna there is no end: there the seclusion rests on one report, and he may claim a seclusion that never happened. -/
namespace Talmud.NoEndToTheHusbandsClaim
open Catalog

def paragraph24 : List String := ["אמר", "רב", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "אף", "לדברי", "רבי", "יוסי", "בר'", "יהודה", "אין", "לדבר", "סוף"]
def paragraph25 : List String := ["אף", "לדברי", "רבי", "יוסי", "בר'", "יהודה", "ולא", "מיבעיא", "למשנתינו", "אדרבה", "למשנתינו", "איכא", "עיקר", "התם", "ליכא", "עיקר"]
def paragraph26 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "א\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "לדברי", "ר'", "יוסי", "בר'", "יהודה", "אף", "למשנתינו", "אין", "לדבר", "סוף"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev endless (warningOnHisWord seclusionOnHisWord : Bool) := warningOnHisWord || seclusionOnHisWord

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 0).take 5 = ["אמר", "רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 9).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 7).take 9 = ["אף", "לדברי", "רבי", "יוסי", "בר'", "יהודה", "אין", "לדבר", "סוף"]) ∧
    (endless true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 43).take 10 = ["לדברי", "ר'", "יוסי", "בר'", "יהודה", "אף", "למשנתינו", "אין", "לדבר", "סוף"]) ∧
    (endless w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NoEndToTheHusbandsClaim

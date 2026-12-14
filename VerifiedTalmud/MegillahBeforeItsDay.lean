import VerifiedTalmud.Catalog
/-! 2a:18–19. The first flag marks Rabbi Akiva’s view, the second a villager who reads on the day of assembly. The ruling is Rabbi Akiva’s; on the Sages’ view, as he reports it, the reading is only in its time. The first flag marks years set in order with Israel on its land, the second the present time. He permits it only in the first case. -/
namespace Talmud.MegillahBeforeItsDay
open Catalog

def paragraph18 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "זו", "דברי", "ר\"ע", "סתימתאה", "דדריש", "זמן", "זמנם", "זמניהם", "אבל", "חכ\"א", "אין", "קורין", "אותה", "אלא", "בזמנה"]
def paragraph19 : List String := ["מיתיבי", "א\"ר", "יהודה", "אימתי", "בזמן", "שהשנים", "כתיקנן", "וישראל", "שרויין", "על", "אדמתן", "אבל", "בזמן", "הזה", "הואיל", "ומסתכלין", "בה", "אין", "קורין", "אותה", "אלא", "בזמנה"]

def words : List String := paragraph18 ++ paragraph19
abbrev earlyByAkiva (akivaView villager : Bool) : Bool := akivaView && villager
abbrev earlyByYehuda (properYears nowadays : Bool) : Bool := properYears && !nowadays

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["ר\"ע"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["זו", "דברי", "ר\"ע", "סתימתאה"]) ∧
    (earlyByAkiva true true = true ∧ earlyByAkiva false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 3 = ["בזמן", "שהשנים", "כתיקנן"]) ∧
    (earlyByYehuda true false = true ∧ earlyByYehuda p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MegillahBeforeItsDay

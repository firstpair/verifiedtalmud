import VerifiedTalmud.Catalog
/-! 2a:22–23. The flags mark the present time and villagers who would read early. Rabba bar bar Ḥana in the name of Rabbi Yoḥanan: the early dates are the anonymous view of Rabbi Akiva; the Sages say that nowadays, since people look to the reading to reckon Passover, it is read only in its time. The flags mark that the years are in order and that Israel dwells on its land. Rabbi Yehuda: only then may it be advanced; otherwise it is read only in its time. -/
namespace Talmud.MegillaReadOnlyInItsTime
open Catalog

def paragraph22 : List String := ["א\"ד", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "זו", "דברי", "ר\"ע", "סתימתאה", "אבל", "חכמים", "אמרו", "בזמן", "הזה", "הואיל", "ומסתכלין", "בה", "אין", "קורין", "אותה", "אלא", "בזמנה"]
def paragraph23 : List String := ["תניא", "נמי", "הכי", "אמר", "רבי", "יהודה", "אימתי", "בזמן", "שהשנים", "כתיקנן", "וישראל", "שרויין", "על", "אדמתן", "אבל", "בזמן", "הזה", "הואיל", "ומסתכלין", "בה", "אין", "קורין", "אותה", "אלא", "בזמנה"]

def words : List String := paragraph22 ++ paragraph23
abbrev earlyReading (nowadays villagers : Bool) : Bool := villagers && !nowadays
abbrev mayAdvance (yearsInOrder onLand : Bool) : Bool := yearsInOrder && onLand

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 2).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 11).take 1 = ["ר\"ע"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 10 = ["בזמן", "הזה", "הואיל", "ומסתכלין", "בה", "אין", "קורין", "אותה", "אלא", "בזמנה"]) ∧
    (earlyReading false true = true ∧ earlyReading true v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (y o : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 7 = ["בזמן", "שהשנים", "כתיקנן", "וישראל", "שרויין", "על", "אדמתן"]) ∧
    (mayAdvance true true = true ∧ mayAdvance y false = false ∧ mayAdvance false o = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases o <;> decide

end Talmud.MegillaReadOnlyInItsTime

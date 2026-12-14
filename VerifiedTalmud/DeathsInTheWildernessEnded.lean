import VerifiedTalmud.Catalog
/-! 30b:12. In the name of Rabbi Yoḥanan: it is the day the deaths in the wilderness ended. The flag marks that they had ended. While the generation was still dying there was no divine speech to Moses; once they had died, it returned. -/
namespace Talmud.DeathsInTheWildernessEnded
open Catalog

def words : List String := ["(אמר)", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "יום", "שכלו", "בו", "מתי", "מדבר", "דאמר", "מר", "עד", "שלא", "כלו", "מתי", "מדבר", "לא", "היה", "דבור", "עם", "משה", "שנאמר", "(דברים", "ב,", "טז)", "ויהי", "כאשר", "תמו", "כל", "אנשי", "המלחמה", "למות", "וידבר", "ה'", "אלי", "אלי", "היה", "הדבור"]

abbrev speechToMoses (deathsEnded : Bool) : Bool := deathsEnded

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «moses» then decide ((words.drop 22).take 2 = ["עם", "משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 7).take 5 = ["יום", "שכלו", "בו", "מתי", "מדבר"]) ∧
    (speechToMoses true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 19).take 5 = ["לא", "היה", "דבור", "עם", "משה"]) ∧
    (speechToMoses false = false ∧ speechToMoses true ≠ speechToMoses false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathsInTheWildernessEnded

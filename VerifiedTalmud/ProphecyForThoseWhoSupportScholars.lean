import VerifiedTalmud.Catalog
/-! 34b:18. The first flag marks one who supports a Torah scholar (marrying his daughter to one, trading for one, or benefiting one from his property), the second a scholar himself. The prophets prophesied of the supporter’s reward. With the flags as above: the scholars’ own reward is beyond any prophecy (“no eye has seen”), so it is not among what the prophets foretold. -/
namespace Talmud.ProphecyForThoseWhoSupportScholars
open Catalog

def words : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כל", "הנביאים", "כולן", "לא", "נתנבאו", "אלא", "למשיא", "בתו", "לתלמיד", "חכם", "ולעושה", "פרקמטיא", "לת\"ח", "ולמהנה", "ת\"ח", "מנכסיו", "אבל", "תלמידי", "חכמים", "עצמן", "(ישעיהו", "סד,", "ג)", "עין", "לא", "ראתה", "אלהים", "זולתך", "יעשה", "למחכה", "לו"]

abbrev prophesiedFor (supportsScholar isScholar : Bool) := supportsScholar && !isScholar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 4 = ["א\"ר", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["א\"ר", "יוחנן", "כל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 10 = ["כל", "הנביאים", "כולן", "לא", "נתנבאו", "אלא", "למשיא", "בתו", "לתלמיד", "חכם"]) ∧
    (prophesiedFor true false = true ∧ prophesiedFor false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["אבל", "תלמידי", "חכמים", "עצמן"]) ∧
    (prophesiedFor s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProphecyForThoseWhoSupportScholars

import VerifiedTalmud.Catalog
/-! 56b:18. Zechariah supplies the donkey image. In the cat case the text contrasts two pronunciations. These flags represent favorable interpretations within the passage only. Match white grapes to a white horse and black grapes to a red horse. Being in season corresponds to walking calmly. Under this pairing the two classifications agree. -/
namespace Talmud.DreamsOfGrapesAndHorses
open Catalog

def words : List String := ["הרואה", "חמור", "בחלום", "יצפה", "לישועה", "שנאמר", "(זכריה", "ט,", "ט)", "הנה", "מלכך", "יבא", "לך", "צדיק", "ונושע", "הוא", "עני", "ורוכב", "על", "חמור", "הרואה", "חתול", "בחלום", "באתרא", "דקרו", "ליה", "שונרא", "נעשית", "לו", "שירה", "נאה", "שינרא", "נעשה", "לו", "שינוי", "רע", "הרואה", "ענבים", "בחלום", "לבנות", "בין", "בזמנן", "בין", "שלא", "בזמנן", "יפות", "שחורות", "בזמנן", "יפות", "שלא", "בזמנן", "רעות", "הרואה", "סוס", "לבן", "בחלום", "בין", "בנחת", "בין", "ברדוף", "יפה", "לו", "אדום", "בנחת", "יפה", "ברדוף", "קשה"]

abbrev grapes1491 (white season : Bool) := white || season
abbrev horse1491 (white running : Bool) := white || !running
abbrev omen1491 (donkey shunra : Bool) := donkey || shunra

def inPassage (p : Person) : Bool :=
  if p = «zechariah» then decide ((words.drop 6).take 1 = ["(זכריה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «zechariah» = true ∧
     (words.drop 0).take 5 = ["הרואה", "חמור", "בחלום", "יצפה", "לישועה"] ∧
     (words.drop 23).take 13 = ["באתרא", "דקרו", "ליה", "שונרא", "נעשית", "לו", "שירה", "נאה", "שינרא", "נעשה", "לו", "שינוי", "רע"]) ∧
    (omen1491 d true ≠ omen1491 d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w s : Bool) :
    (inPassage «zechariah» = true ∧
     (words.drop 46).take 6 = ["שחורות", "בזמנן", "יפות", "שלא", "בזמנן", "רעות"] ∧
     (words.drop 62).take 5 = ["אדום", "בנחת", "יפה", "ברדוף", "קשה"]) ∧
    (grapes1491 w s = horse1491 w (!s) ∧ (grapes1491 w s = false ↔ w = false ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.DreamsOfGrapesAndHorses

import VerifiedTalmud.Catalog
/-! 89a:11. First flag: there were lamps burning, beds spread and people coming and going; second: a pretext was given. Only such signs without a pretext make a rumor. First flag: only an echo was heard; second: people said it. Rabba bar bar Ḥana in Rabbi Yoḥanan’s name: a mere echo is not a rumor. -/
namespace Talmud.LampsBurningAndBedsSpread
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "לא", "ששמעו", "קול", "הברה", "אלא", "כדי", "שיהו", "נרות", "דולקות", "ומטות", "מוצעות", "ובני", "אדם", "נכנסין", "ויוצאין", "אמרו", "דבר", "זה", "הוא", "קול", "לא", "אמרו", "דבר", "זהו", "אמתלא"]

abbrev isRumor (lampsBedsPeople pretext : Bool) : Bool := lampsBedsPeople && !pretext
abbrev concern (echoOnly said : Bool) : Bool := said && !echoOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 4 = ["נרות", "דולקות", "ומטות", "מוצעות"]) ∧
    (isRumor true false = true ∧ isRumor false p = false ∧ isRumor true true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["לא", "ששמעו", "קול", "הברה"]) ∧
    (concern true s = false ∧ concern false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LampsBurningAndBedsSpread

import VerifiedTalmud.Catalog
/-! 60b:4. If he atoned he finished, and if not, he did not finish. The first flag is atonement; the second that all the sprinklings were done. Rabbi Yehuda reads “if he finished, he atoned”: if he omitted one of the sprinklings he has done nothing. Rabbi Yehuda, answering Rabbi Akiva, is taken to be the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.AtonementAndCompletion
open Catalog

def words : List String := ["כדתניא", "(ויקרא", "טז,", "כ)", "וכלה", "מכפר", "את", "הקודש", "אם", "כפר", "כלה", "ואם", "לא", "כפר", "לא", "כלה", "דברי", "ר'", "עקיבא", "אמר", "לו", "ר'", "יהודה", "מפני", "מה", "לא", "נאמר", "אם", "כלה", "כפר", "ואם", "לא", "כלה", "לא", "כפר", "שאם", "חיסר", "אחת", "מן", "המתנות", "לא", "עשה", "ולא", "כלום"]

abbrev completed (atoned allGifts : Bool) := atoned && allGifts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 16).take 3 = ["דברי", "ר'", "עקיבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 4 = ["אמר", "לו", "ר'", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 8 = ["אם", "כפר", "כלה", "ואם", "לא", "כפר", "לא", "כלה"]) ∧
    (completed a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 9 = ["שאם", "חיסר", "אחת", "מן", "המתנות", "לא", "עשה", "ולא", "כלום"]) ∧
    (completed c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AtonementAndCompletion

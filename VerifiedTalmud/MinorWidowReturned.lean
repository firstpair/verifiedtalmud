import VerifiedTalmud.Catalog
/-! 89b:1. Returned. Still a girl. -/
namespace Talmud.MinorWidowReturned
open Catalog

def words : List String := ["נערה", "שלא", "בגרה", "והיא", "יתומה", "בוגרת", "ומת", "אביה", "נערה", "בוגרת", "ומת", "אביה", "נערה", "שלא", "בגרה", "ומת", "אביה", "נערה", "שמת", "אביה", "ומשמת", "אביה", "בגרה", "בוגרת", "ואביה", "קיים", "נערה", "בוגרת", "ואביה", "קיים", "ר'", "יהודה", "אומר", "אף", "המשיא", "בתו", "הקטנה", "ונתאלמנה", "או", "נתגרשה", "וחזרה", "אצלו", "עדיין", "היא", "נערה"]

abbrev stillGirl5370 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 5 = ["אף", "המשיא", "בתו", "הקטנה", "ונתאלמנה"]) ∧
    (stillGirl5370 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 5 = ["וחזרה", "אצלו", "עדיין", "היא", "נערה"]) ∧
    (stillGirl5370 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorWidowReturned

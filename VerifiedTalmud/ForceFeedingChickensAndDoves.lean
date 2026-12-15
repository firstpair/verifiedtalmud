import VerifiedTalmud.Catalog
/-! 155b:6–7. One may force-feed chickens into a place they cannot expel the food from, and needless to say place food where they can; for doves of a dovecote or attic only the second is allowed. The flags mark a chicken and feeding where it cannot be expelled. Rav Yosef raises the objection. Rav Yehuda’s, that hamra’a means feeding by hand; anyone the model marks as refuted is he. -/
namespace Talmud.ForceFeedingChickensAndDoves
open Catalog

def paragraph6 : List String := ["מתיב", "רב", "יוסף", "מהלקטין", "לתרנגולין", "ואין", "צריך", "לומר", "שמלקיטין", "ואין", "מלקיטין", "ליוני", "שובך", "וליוני", "עלייה", "ואין", "צריך", "לומר", "שאין", "מהלקטין", "מאי", "מהלקטין", "ומאי", "מלקיטין", "אילימא", "מהלקטין", "דספי", "ליה", "בידים", "מלקיטין", "דשדי", "ליה", "קמייהו", "מכלל", "דיוני", "שובך", "ויוני", "עלייה", "מישדא", "קמייהו", "נמי", "לא"]
def paragraph7 : List String := ["אלא", "לאו", "מהלקטין", "למקום", "שאינה", "יכולה", "להחזיר", "מלקיטין", "למקום", "שיכולה", "להחזיר", "מכלל", "דהמראה", "בכלי", "ותיובתא", "דרב", "יהודה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayFeed (chicken intoPlaceNoReturn : Bool) : Bool := chicken || !intoPlaceNoReturn
abbrev refuted (p : Person) : Bool := decide (p = «rav-yehudah-b-yechezkel»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 57).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 2 = ["מהלקטין", "לתרנגולין"]) ∧
    (mayFeed true n = true ∧ mayFeed false true = false ∧ mayFeed false false = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 56).take 3 = ["ותיובתא", "דרב", "יהודה"]) ∧
    (∀ p : Person, refuted p = true → p = «rav-yehudah-b-yechezkel») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ForceFeedingChickensAndDoves

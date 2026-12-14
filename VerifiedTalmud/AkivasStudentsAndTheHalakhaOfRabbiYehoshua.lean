import VerifiedTalmud.Catalog
/-! 62b:11–12. The flag says the first version of the attribution is meant. The first version names Rav Ḥama bar Abba, who has no catalog entry (none); the alternative names Rabbi Ḥiyya bar Avin. Rav Naḥman identifies the death as askara. The first flag says the man has already fulfilled the mitzva of procreation, the second that Rabbi Yehoshua’s view is followed. Rav Mattana rules like Rabbi Yehoshua, so he continues even after fulfilling it. -/
namespace Talmud.AkivasStudentsAndTheHalakhaOfRabbiYehoshua
open Catalog

def paragraph11 : List String := ["תנא", "כולם", "מתו", "מפסח", "ועד", "עצרת", "אמר", "רב", "חמא", "בר", "אבא", "ואיתימא", "ר'", "חייא", "בר", "אבין", "כולם", "מתו", "מיתה", "רעה", "מאי", "היא", "א\"ר", "נחמן", "אסכרה"]
def paragraph12 : List String := ["א\"ר", "מתנא", "הלכה", "כרבי", "יהושע"]

def words : List String := paragraph11 ++ paragraph12
abbrev reporter (firstVersion : Bool) : Option Person := if firstVersion then none else some «rav-hiyya-b-avin»
abbrev keepsBearing (fulfilled yehoshuaView : Bool) : Bool := !fulfilled || yehoshuaView

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 12).take 4 = ["ר'", "חייא", "בר", "אבין"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 2 = ["נחמן", "אסכרה"]) else
  if p = «rav-matenah» then decide ((words.drop 26).take 2 = ["מתנא", "הלכה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 28).take 2 = ["כרבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 11).take 5 = ["ואיתימא", "ר'", "חייא", "בר", "אבין"]) ∧
    (reporter false = some «rav-hiyya-b-avin» ∧ reporter true = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 3 = ["הלכה", "כרבי", "יהושע"]) ∧
    (keepsBearing true true = true ∧ keepsBearing false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AkivasStudentsAndTheHalakhaOfRabbiYehoshua

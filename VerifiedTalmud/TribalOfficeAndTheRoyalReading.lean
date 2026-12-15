import VerifiedTalmud.Catalog
/-! 11a:20. Use the repeated reference to the Lord his God as the stated link to the passage on kingship. Record Nahshon with the two office flags in the order king and tribal leader. -/
namespace Talmud.TribalOfficeAndTheRoyalReading
open Catalog

def words : List String := ["ואיזהו", "נשיא", "זה", "מלך", "כו':", "תנו", "רבנן", "נשיא", "יכול", "נשיא", "שבט", "כנחשון", "בן", "עמינדב", "ת\"ל", "(ויקרא", "ד,", "כב)", "מכל", "מצות", "ה'", "אלהיו", "ולהלן", "הוא", "אומר", "(דברים", "יז,", "יט)", "למען", "ילמד", "ליראה", "את", "ה'", "אלהיו"]

abbrev broad (king tribal : Bool) := king || tribal
abbrev royal (king _tribal : Bool) := king
abbrev exampleOffice := («nachshon-ben-aminadav», false, true)

def inPassage (p : Person) : Bool :=
  if p = «nachshon-ben-aminadav» then decide ((words.drop 11).take 3 = ["כנחשון", "בן", "עמינדב"]) else
  false

theorem textualCase (k t : Bool) :
    (inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 7).take 4 = ["נשיא", "יכול", "נשיא", "שבט"] ∧
     (words.drop 18).take 4 = ["מכל", "מצות", "ה'", "אלהיו"] ∧
     (words.drop 28).take 6 = ["למען", "ילמד", "ליראה", "את", "ה'", "אלהיו"]) ∧
    (broad k t ≠ royal k t ↔ k = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases t <;> decide

theorem consequence  :
    (inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 0).take 4 = ["ואיזהו", "נשיא", "זה", "מלך"] ∧
     (words.drop 11).take 3 = ["כנחשון", "בן", "עמינדב"]) ∧
    (broad exampleOffice.2.1 exampleOffice.2.2 = true ∧ royal exampleOffice.2.1 exampleOffice.2.2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TribalOfficeAndTheRoyalReading

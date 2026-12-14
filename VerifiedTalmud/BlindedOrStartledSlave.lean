import VerifiedTalmud.Catalog
/-! 24b:9. If his master struck him on the eye and blinded him, or on the ear and deafened him, he goes free. The first flag is that the master struck his body; the second that the sense was lost. Then the slave does not go free even though he cannot see or hear; Rav Shaman therefore asks Rav Ashi whether a sound counts for nothing. Rav Shaman is left unnamed, since the catalog has more than one Rav Shemen. -/
namespace Talmud.BlindedOrStartledSlave
open Catalog

def words : List String := ["ת\"ר", "הכהו", "על", "עינו", "וסמאה", "על", "אזנו", "וחרשה", "עבד", "יוצא", "בהן", "לחירות", "נגד", "עינו", "ואינו", "רואה", "כנגד", "אזנו", "ואינו", "שומע", "אין", "עבד", "יוצא", "בהן", "לחירות", "אמר", "רב", "שמן", "לרב", "אשי", "למימרא", "דקלא", "לאו", "כלום", "הוא"]

abbrev freedBy (struckBody senseLost : Bool) := struckBody && senseLost

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 28).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 11 = ["הכהו", "על", "עינו", "וסמאה", "על", "אזנו", "וחרשה", "עבד", "יוצא", "בהן", "לחירות"]) ∧
    (freedBy true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 13 = ["נגד", "עינו", "ואינו", "רואה", "כנגד", "אזנו", "ואינו", "שומע", "אין", "עבד", "יוצא", "בהן", "לחירות"]) ∧
    (freedBy false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BlindedOrStartledSlave

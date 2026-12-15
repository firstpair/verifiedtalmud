import VerifiedTalmud.Catalog
/-! 67a:6–7. Five acts of worship (worship, sacrifice, burn incense, pour a libation, bow down), each in three forms (I shall, I shall go and, let us go and); n is the number of statements listed. The first flag marks that the inciter is a prophet, the second that he incited a multitude. An ordinary person who incites an individual is stoned; a prophet, or one who incites a multitude, is strangled. -/
namespace Talmud.TheInciterBeforeHiddenWitnesses
open Catalog

def paragraph6 : List String := ["האומר", "אעבוד", "אלך", "ואעבוד", "נלך", "ונעבוד", "אזבח", "אלך", "ואזבח", "נלך", "ונזבח", "אקטיר", "אלך", "ואקטיר", "נלך", "ונקטיר", "אנסך", "אלך", "ואנסך", "נלך", "וננסך", "אשתחוה", "אלך", "ואשתחוה", "נלך", "ונשתחוה:"]
def paragraph7 : List String := ["גמ׳", "המסית", "זה", "הדיוט", "טעמא", "דהדיוט", "הא", "נביא", "בחנק", "והמסית", "את", "ההדיוט", "טעמא", "דיחיד", "הא", "רבים", "בחנק"]

def words : List String := paragraph6 ++ paragraph7
abbrev acts : Nat := 5
abbrev forms : Nat := 3
abbrev stoned (prophet many : Bool) : Bool := !prophet && !many

theorem textualCase (n : Nat) :
    ((words.drop 1).take 5 = ["אעבוד", "אלך", "ואעבוד", "נלך", "ונעבוד"]) ∧
    (n = acts * forms → n = 15) := by
  refine ⟨by decide, ?_⟩
  unfold acts forms
  omega

theorem consequence (p m : Bool) :
    ((words.drop 30).take 5 = ["טעמא", "דהדיוט", "הא", "נביא", "בחנק"]) ∧
    (stoned false false = true ∧ stoned true m = false ∧ stoned p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.TheInciterBeforeHiddenWitnesses

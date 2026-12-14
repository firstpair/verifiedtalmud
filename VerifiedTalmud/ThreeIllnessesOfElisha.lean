import VerifiedTalmud.Catalog
/-! 107b:16. One for setting bears on the children, one for pushing Gehazi away with both hands, and the one he died of: three. “Elisha fell ill with his illness of which he died” implies earlier illnesses; before the last there were two, whatever the count of the last. -/
namespace Talmud.ThreeIllnessesOfElisha
open Catalog

def words : List String := ["ת\"ר", "ג'", "חלאים", "חלה", "אלישע", "אחד", "שגירה", "דובים", "בתינוקות", "ואחד", "שדחפו", "לגחזי", "בשתי", "ידים", "ואחד", "שמת", "בו", "[שנא'", "(מלכים", "ב", "יג,", "יד)", "ואלישע", "חלה", "את", "חליו", "וגו']"]

abbrev illnesses (bears gehazi dying : Nat) : Nat := bears + gehazi + dying

def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 2).take 3 = ["חלאים", "חלה", "אלישע"]) else
  if p = «gechazi» then decide ((words.drop 10).take 2 = ["שדחפו", "לגחזי"]) else
  false

theorem textualCase  :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     (words.drop 2).take 7 = ["חלאים", "חלה", "אלישע", "אחד", "שגירה", "דובים", "בתינוקות"]) ∧
    (illnesses 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     (words.drop 9).take 5 = ["ואחד", "שדחפו", "לגחזי", "בשתי", "ידים"]) ∧
    (illnesses 1 1 d = d + 2) := by
  refine ⟨by decide, ?_⟩
  unfold illnesses
  omega

end Talmud.ThreeIllnessesOfElisha

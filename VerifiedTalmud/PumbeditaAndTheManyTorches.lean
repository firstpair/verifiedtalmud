import VerifiedTalmud.Catalog
/-! 23b:2. The identification is local to this description of the signal. The list has one torch per participant on a roof. It counts individual sources without modeling their visual appearance. -/
namespace Talmud.PumbeditaAndTheManyTorches
open Catalog

def words : List String := ["מאי", "גולה", "אמר", "רב", "יוסף", "זו", "פומבדיתא", "מאי", "כמדורת", "האש", "תנא", "כל", "אחד", "ואחד", "נוטל", "אבוקה", "בידו", "ועולה", "לראש", "גגו"]

abbrev referent := («rav-yosef-b-chiyya»,"Pumbedita")
abbrev lights (participants : Nat) := List.replicate participants true

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 7 = ["מאי", "גולה", "אמר", "רב", "יוסף", "זו", "פומבדיתא"]) ∧
    (referent.1 = «rav-yosef-b-chiyya» ∧ referent.2 = "Pumbedita") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 9 = ["כל", "אחד", "ואחד", "נוטל", "אבוקה", "בידו", "ועולה", "לראש", "גגו"]) ∧
    ((lights n).length = n) := by
  refine ⟨by decide, ?_⟩
  simp [lights]

end Talmud.PumbeditaAndTheManyTorches

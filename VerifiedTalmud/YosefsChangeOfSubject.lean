import VerifiedTalmud.Catalog
import VerifiedTalmud.WitnessSession
/-! 114b:1. Import the two withdrawal windows from 114a. Let s be the first rising and d the change of subject. The mnemonic selects Rav Yosef for this matter. Measure elapsed time from the original transaction. Rising and a change of subject have both already occurred. -/
namespace Talmud.YosefsChangeOfSubject
open Catalog

def words : List String := ["מענינא", "לענינא", "ה\"נ", "דקמו", "והדר", "יתיבו", "והלכתא", "כוותיה", "דרב", "יוסף", "בשדה", "ענין", "ומחצה:"]

abbrev window := Talmud.WitnessSession.openWindow

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (t s d : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 2 = ["מענינא", "לענינא"] ∧
     (words.drop 6).take 7 = ["והלכתא", "כוותיה", "דרב", "יוסף", "בשדה", "ענין", "ומחצה:"]) ∧
    ((t < s ∧ ¬ window «rav-yosef-b-chiyya» t s d) ↔ d ≤ t ∧ t < s) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  simpa [window,Talmud.WitnessSession.openWindow,h] using Talmud.WitnessSession.gap t s d

theorem consequence (t s d : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 3 = ["דקמו", "והדר", "יתיבו"]) ∧
    (s ≤ t → d ≤ t → ¬ t < s ∧ ¬ window «rav-yosef-b-chiyya» t s d) := by
  refine ⟨by decide, ?_⟩
  unfold window Talmud.WitnessSession.openWindow
  omega

end Talmud.YosefsChangeOfSubject

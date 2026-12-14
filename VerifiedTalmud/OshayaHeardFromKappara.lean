import VerifiedTalmud.Catalog
/-! 24a:15. The rejection of the proof supposes that he heard it from his teacher bar Kappara. His father is not named and is not modeled. Under the alternative the recorded source is the teacher, so the attempt to identify the father’s view fails. -/
namespace Talmud.OshayaHeardFromKappara
open Catalog

def words : List String := ["תסתיים", "דאבוה", "דרב", "אושעיא", "דאמר", "אין", "מתאחין", "דאמר", "רב", "אושעיא", "אין", "מתאחין", "ממאן", "שמיע", "ליה", "לאו", "מאבוה", "לא", "מבר", "קפרא", "רביה", "שמיע", "ליה"]

abbrev heardFrom (p : Person) : Option Person := if p = «rabbi-oshaya» then some «bar-kappara» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 7).take 3 = ["דאמר", "רב", "אושעיא"]) else
  if p = «bar-kappara» then decide ((words.drop 19).take 1 = ["קפרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 18).take 5 = ["מבר", "קפרא", "רביה", "שמיע", "ליה"]) ∧
    (heardFrom «rabbi-oshaya» = some «bar-kappara») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 12).take 5 = ["ממאן", "שמיע", "ליה", "לאו", "מאבוה"]) ∧
    (heardFrom «rabbi-oshaya» ≠ none ∧ heardFrom «bar-kappara» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OshayaHeardFromKappara

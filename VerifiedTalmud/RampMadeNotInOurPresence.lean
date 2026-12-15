import VerifiedTalmud.Catalog
/-! 122a:9. The flags mark that the gentile made the ramp for the Jews’ sake and that he made it in their presence. Rabban Gamliel (taken as Rabban Gamliel of Yavne, who travelled by ship with the elders) says: since he made it not in our presence, we may descend on it. The Gemara proposes reading “since he made it, we may descend”, so that a ramp made for gentiles may be used. Under either reading a ramp made for the Jews before their eyes is forbidden. -/
namespace Talmud.RampMadeNotInOurPresence
open Catalog

def words : List String := ["מיתיבי", "אמר", "להן", "רבן", "גמליאל", "הואיל", "ושלא", "בפנינו", "עשאו", "נרד", "בו", "אימא", "הואיל", "ועשאו", "נרד", "בו"]

abbrev mayDescend (madeForJews madeInOurPresence : Bool) : Bool := !(madeForJews && madeInOurPresence)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 4).take 1 = ["גמליאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 5).take 6 = ["הואיל", "ושלא", "בפנינו", "עשאו", "נרד", "בו"]) ∧
    (mayDescend m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 11).take 5 = ["אימא", "הואיל", "ועשאו", "נרד", "בו"]) ∧
    (mayDescend true true = false ∧ mayDescend false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RampMadeNotInOurPresence

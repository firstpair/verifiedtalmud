import VerifiedTalmud.Catalog
/-! 18a:28. Rabba bar bar Hana was carrying the burden. Identify the referent with the thing to be transferred, keeping the camel as the destination. Use the traveler’s sense to gloss the Psalm, as in the account. Restrict the candidates to the two objects in the episode. -/
namespace Talmud.TheTravelersGlossOnYehav
open Catalog

def words : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "(תהלים", "נה,", "כג)", "השלך", "על", "ה'", "יהבך", "אמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "אזילנא", "בהדי", "ההוא", "טייעא", "וקא", "דרינא", "טונא", "ואמר", "לי", "שקול", "יהביך", "ושדי", "אגמלאי"]

inductive Object where | burden | camel deriving DecidableEq
abbrev fits (meaning : Object) := meaning = Object.burden

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 13).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 24).take 3 = ["וקא", "דרינא", "טונא"] ∧
     (words.drop 29).take 4 = ["שקול", "יהביך", "ושדי", "אגמלאי"]) ∧
    (fits .burden ∧ ¬ fits .camel) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Object) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 8).take 4 = ["השלך", "על", "ה'", "יהבך"] ∧
     (words.drop 29).take 2 = ["שקול", "יהביך"]) ∧
    (fits a → fits b → a = b) := by
  refine ⟨by decide, ?_⟩
  intro h k; exact Eq.trans h (Eq.symm k)

end Talmud.TheTravelersGlossOnYehav

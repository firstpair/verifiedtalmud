import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57b:22. The flag marks donkeys carrying earth out of Babylon, which Rava greets as fulfilling the verse about sweeping it away. Let t be an amount of earth and d the part he carries out in his scarf, in one unit. -/
namespace Talmud.DustOfBabylon
open Catalog

def words : List String := ["רבא", "כי", "הוה", "חזי", "חמרי", "דשקלי", "עפרא", "טריף", "להו", "ידא", "על", "גבייהו", "ואמר", "רהוטו", "צדיקי", "למעבד", "רעותא", "דמרייכו", "מר", "בריה", "דרבינא", "כי", "הוה", "מטי", "לבבל", "הוה", "שקיל", "עפרא", "בסודריה", "ושדי", "לברא", "לקיים", "מה", "שנא'", "(ישעיהו", "יד,", "כג)", "וטאטאתיה", "במטאטא", "השמד", "אמר", "רב", "אשי", "אנא", "הא", "דרב", "המנונא", "לא", "שמיע", "לי", "אלא", "מדעתאי", "בריכתינהו", "לכולהו"]

abbrev doesWill (carriesDust : Bool) := carriesDust

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «mar-b-ravina» then decide ((words.drop 18).take 3 = ["מר", "בריה", "דרבינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 34).take 1 = ["(ישעיהו"]) else
  if p = «rav-ashi» then decide ((words.drop 41).take 2 = ["רב", "אשי"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((words.drop 45).take 2 = ["דרב", "המנונא"]) else
  false

theorem textualCase (c : Bool) :
    (participant «isaiah» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 13).take 5 = ["רהוטו", "צדיקי", "למעבד", "רעותא", "דמרייכו"]) ∧
    (doesWill c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d t : Nat) :
    (participant «isaiah» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 25).take 6 = ["הוה", "שקיל", "עפרא", "בסודריה", "ושדי", "לברא"]) ∧
    (0 < d → d ≤ t → t - d < t)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DustOfBabylon

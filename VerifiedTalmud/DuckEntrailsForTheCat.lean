import VerifiedTalmud.Catalog
/-! 142b:19–20. The first flag says the item is fit to be eaten raw by a person, the second that it is fit for an animal. Read precisely, Rava permits moving the dove only because a person could eat it raw, as Rabbi Yehuda would hold; fitness for an animal would not help. Rava had the duck’s intestines, unfit for a person, thrown to the cat, so by his own practice fitness for an animal suffices. The two rules disagree exactly on food fit only for an animal. -/
namespace Talmud.DuckEntrailsForTheCat
open Catalog

def paragraph19 : List String := ["טעמא", "דחזי", "לאומצא", "הא", "לא", "חזי", "לאומצא", "לא", "למימרא", "דרבא", "כרבי", "יהודה", "סבירא", "ליה"]
def paragraph20 : List String := ["והאמר", "רבא", "לשמעיה", "טווי", "לי", "בר", "אווזא", "ושדי", "מיעיה", "לשונרא"]

def words : List String := paragraph19 ++ paragraph20
abbrev inferred (rawForPerson forAnimal : Bool) : Bool := rawForPerson
abbrev ravaPractice (rawForPerson forAnimal : Bool) : Bool := rawForPerson || forAnimal

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["למימרא", "דרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["טעמא", "דחזי", "לאומצא", "הא", "לא", "חזי", "לאומצא", "לא"]) ∧
    (inferred true a = true ∧ inferred false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 7 = ["טווי", "לי", "בר", "אווזא", "ושדי", "מיעיה", "לשונרא"]) ∧
    (ravaPractice false true = true ∧ inferred false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DuckEntrailsForTheCat

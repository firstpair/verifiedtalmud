import VerifiedTalmud.Catalog
/-! 5b:3–4. The flags mark an object on water and an object that is itself water. A nut on water is not at rest. The flag marks the side of the question that follows the nut, which lies still in its vessel. The question is left unresolved. -/
namespace Talmud.NutInAFloatingVessel
open Catalog

def paragraph3 : List String := ["אלא", "אמר", "רבא", "כגון", "שקלט", "מע\"ג", "גומא", "גומא", "פשיטא", "מהו", "דתימא", "מים", "ע\"ג", "מים", "לאו", "הנחה", "הוא", "קמ\"ל"]
def paragraph4 : List String := ["ואזדא", "רבא", "לטעמיה", "דאמר", "רבא", "מים", "ע\"ג", "מים", "היינו", "הנחתן", "אגוז", "ע\"ג", "מים", "לאו", "היינו", "הנחתו", "בעי", "רבא", "אגוז", "בכלי", "וכלי", "צף", "ע\"ג", "מים", "בתר", "אגוז", "אזלינן", "והא", "נייח", "או", "דילמא", "בתר", "כלי", "אזלינן", "והא", "לא", "נייח", "דנייד", "תיקו"]

def words : List String := paragraph3 ++ paragraph4
abbrev atRest (onWater isWater : Bool) := !onWater || isWater
abbrev nutInVessel (followNut : Bool) := followNut || atRest true false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "כגון"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אלא", "אמר", "רבא", "כגון", "שקלט"]) ∧
    (atRest o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 42).take 15 = ["בתר", "אגוז", "אזלינן", "והא", "נייח", "או", "דילמא", "בתר", "כלי", "אזלינן", "והא", "לא", "נייח", "דנייד", "תיקו"]) ∧
    (atRest true false = false ∧ nutInVessel f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NutInAFloatingVessel

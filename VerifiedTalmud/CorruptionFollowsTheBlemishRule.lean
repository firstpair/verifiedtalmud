import VerifiedTalmud.Catalog
/-! 57a:13–14. The first flag says a blemish disqualifies this kind of animal, the second that a matter of licentiousness or idol worship touched it. Corruption disqualifies only where a blemish does; animal tithe is not disqualified by a blemish, so these do not disqualify it either. The numbers stand for the six kinds in order: 0 an animal that copulated with a person, 1 one that was the object of bestiality, 2 one set aside for idol worship, 3 one worshipped, 4 a harlot’s payment, 5 the price of a dog (juxtaposed to the harlot’s payment). Kind 1 is licentiousness, kind 2 idol worship. -/
namespace Talmud.CorruptionFollowsTheBlemishRule
open Catalog

def paragraph13 : List String := ["וכל", "שהמום", "פוסל", "בו", "דבר", "ערוה", "ועבודה", "זרה", "פוסלין", "בו", "וכל", "שאין", "המום", "פוסל", "בו", "אין", "דבר", "ערוה", "ועבודה", "זרה", "פוסלין", "בו", "והאי", "מעשר", "הואיל", "ולא", "פסיל", "ביה", "מומא", "דכתיב", "(ויקרא", "כז,", "לג)", "לא", "יבקר", "בין", "טוב", "לרע", "ולא", "ימירנו", "דבר", "ערוה", "ועבודה", "זרה", "נמי", "לא", "פסיל", "ביה"]
def paragraph14 : List String := ["רובע", "ונרבע", "דבר", "ערוה", "מוקצה", "ונעבד", "עבודה", "זרה", "ואתנן", "דבר", "ערוה", "ומחיר", "איתקש", "לאתנן"]

def words : List String := paragraph13 ++ paragraph14
abbrev disqualified (blemishRule corrupt : Bool) : Bool := blemishRule && corrupt
abbrev kindOf (n : Nat) : Nat := if n = 2 ∨ n = 3 then 2 else 1

theorem textualCase (c : Bool) :
    ((words.drop 0).take 10 = ["וכל", "שהמום", "פוסל", "בו", "דבר", "ערוה", "ועבודה", "זרה", "פוסלין", "בו"]) ∧
    (disqualified false c = false ∧ disqualified true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 48).take 8 = ["רובע", "ונרבע", "דבר", "ערוה", "מוקצה", "ונעבד", "עבודה", "זרה"]) ∧
    (((List.range 6).filter (fun n => kindOf n = 1)).length = 4 ∧ ((List.range 6).filter (fun n => kindOf n = 2)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CorruptionFollowsTheBlemishRule

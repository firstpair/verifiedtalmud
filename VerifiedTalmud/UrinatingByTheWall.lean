import VerifiedTalmud.Catalog
/-! 19b:5–6. Wall 0 is brick (three handbreadths), wall 1 stone (one handbreadth), other values hard rock (no distance). This baraita refutes Rabba bar bar Ḥana. The verse means: I will not leave Ahab even a creature whose way is to urinate against a wall, a dog. The flags mark any person and such a creature. -/
namespace Talmud.UrinatingByTheWall
open Catalog

def paragraph5 : List String := ["תא", "שמע", "לא", "ישתין", "אדם", "מים", "בצד", "כותלו", "של", "חבירו", "אלא", "אם", "כן", "הרחיק", "ממנו", "ג'", "טפחים", "בד\"א", "בכותל", "לבינים", "אבל", "בכותל", "אבנים", "בכדי", "שלא", "יזיק", "וכמה", "טפח", "ושל", "צונמא", "מותר", "תיובתא", "דרבה", "בר", "בר", "חנה", "תיובתא"]
def paragraph6 : List String := ["והא", "רבה", "בר", "בר", "חנה", "קרא", "קאמר", "התם", "הכי", "קאמר", "אפילו", "מידי", "דדרכיה", "לאישתוני", "בקיר", "לא", "שביקנא", "ליה", "ומאי", "ניהו", "כלבא"]

def words : List String := paragraph5 ++ paragraph6
abbrev distance (wall : Nat) : Nat := if wall = 0 then 3 else if wall = 1 then 1 else 0
abbrev cutOff (anyone dogLike : Bool) := anyone || dogLike

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 31).take 5 = ["תיובתא", "דרבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 10).take 7 = ["אלא", "אם", "כן", "הרחיק", "ממנו", "ג'", "טפחים"]) ∧
    (distance 0 = 3 ∧ distance 1 = 1 ∧ distance (k + 2) = 0) := by
  refine ⟨by decide, ?_⟩
  simp [distance] <;> omega

theorem consequence (a : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 47).take 8 = ["אפילו", "מידי", "דדרכיה", "לאישתוני", "בקיר", "לא", "שביקנא", "ליה"]) ∧
    (cutOff a true = true ∧ cutOff a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UrinatingByTheWall

import VerifiedTalmud.Catalog
/-! 17b:18–19. Following the start, it is damage by the animal’s own body, and he pays full damage; following the breaking, it is like pebbles, and he pays half. The one with the stick is exempt, as he broke a broken vessel. Plain Rabba is Rabba bar Naḥmani. -/
namespace Talmud.VesselTroddenThatRolledAway
open Catalog

def paragraph18 : List String := ["בעי", "רבא", "דרסה", "על", "כלי", "ולא", "שברתו", "ונתגלגל", "למקום", "אחר", "ונשבר", "מהו", "בתר", "מעיקרא", "אזלינא", "וגופיה", "הוא", "או", "דלמא", "בתר", "תבר", "מנא", "אזלינא", "וצרורות", "נינהו"]
def paragraph19 : List String := ["תפשוט", "ליה", "מדרבה", "דאמר", "רבה", "זרק", "כלי", "מראש", "הגג", "ובא", "אחר", "ושברו", "במקל", "פטור", "דאמרינן", "ליה", "מנא", "תבירא", "תבר", "לרבה", "פשיטא", "ליה", "לרבא", "מבעיא", "ליה"]

def words : List String := paragraph18 ++ paragraph19
abbrev payment (damage : Nat) (followStart : Bool) : Nat := if followStart then damage else damage / 2
abbrev stickBreakerPays (thrownFromRoof : Bool) (value : Nat) : Nat := if thrownFromRoof then 0 else value

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 27).take 1 = ["מדרבה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 3 = ["בתר", "מעיקרא", "אזלינא"]) ∧
    (payment d true = d ∧ payment d false = d / 2) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

theorem consequence (v : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 30).take 9 = ["זרק", "כלי", "מראש", "הגג", "ובא", "אחר", "ושברו", "במקל", "פטור"]) ∧
    (stickBreakerPays true v = 0 ∧ stickBreakerPays false v = v) := by
  refine ⟨by decide, ?_⟩
  simp [stickBreakerPays]

end Talmud.VesselTroddenThatRolledAway

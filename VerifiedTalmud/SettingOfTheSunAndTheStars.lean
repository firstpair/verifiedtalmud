import VerifiedTalmud.Catalog
/-! 2b:3–4. If “the sun sets” means full sunset, the day clears and the priest waits for it; if it means the setting of its light, the man is purified earlier. The flags mark the full-sunset reading and the emergence of the stars. In the West they had not heard Rabba bar Rav Sheila’s explanation. A baraita gives the emergence of the stars as the sign, so the verse means full sunset. The flags mark the baraita’s sign and the stars. -/
namespace Talmud.SettingOfTheSunAndTheStars
open Catalog

def paragraph3 : List String := ["במערבא", "הא", "דרבה", "בר", "רב", "שילא", "לא", "שמיע", "להו", "ובעו", "לה", "מיבעיא", "האי", "ובא", "השמש", "ביאת", "שמשו", "הוא", "ומאי", "וטהר", "טהר", "יומא", "או", "דילמא", "ביאת", "אורו", "הוא", "ומאי", "וטהר", "טהר", "גברא"]
def paragraph4 : List String := ["והדר", "פשטו", "לה", "מברייתא", "מדקתני", "בברייתא", "סימן", "לדבר", "צאת", "הכוכבים", "שמע", "מינה", "ביאת", "שמשו", "הוא", "ומאי", "וטהר", "טהר", "יומא:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayEat (fullSunset starsOut : Bool) := !fullSunset || starsOut
abbrev readingConfirmed (baraitaSign starsSign : Bool) := baraitaSign && starsSign

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 2).take 4 = ["דרבה", "בר", "רב", "שילא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     (words.drop 15).take 7 = ["ביאת", "שמשו", "הוא", "ומאי", "וטהר", "טהר", "יומא"]) ∧
    (mayEat false s = true ∧ mayEat true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     (words.drop 37).take 4 = ["סימן", "לדבר", "צאת", "הכוכבים"]) ∧
    (readingConfirmed true s = s ∧ readingConfirmed false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SettingOfTheSunAndTheStars

import VerifiedTalmud.Catalog
/-! 15b:7–8. The first flag marks liquids that have left all of them, the second liquids that spurted with all their force. While still on their bodies they are pure. The flags are as before. He speaks of liquids that spurted out with force, which count at once. -/
namespace Talmud.RainOnAZavAndOneImpure
open Catalog

def paragraph7 : List String := ["והיכא", "איתמר", "דרב", "יוסף", "אהא", "זב", "וטמא", "מת", "שהיו", "מהלכים", "וירדו", "עליהם", "גשמים", "אע\"פ", "שסוחטין", "זה", "את", "זה", "משקין", "היורדין", "מצד", "העליון", "לצד", "התחתון", "טהורים", "שאין", "מחשבין", "אלא", "שיצאו", "מכולן"]
def paragraph8 : List String := ["יצאו", "מכולן", "הרי", "מכשירין", "שאין", "נחשבין", "אלא", "לאחר", "שיצאו", "מגופו", "אמר", "רב", "יוסף", "בניתזין", "בכל", "כחן:"]

def words : List String := paragraph7 ++ paragraph8
abbrev drippingPure (leftThemAll spurted : Bool) : Bool := !leftThemAll && !spurted

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 40).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 7 = ["משקין", "היורדין", "מצד", "העליון", "לצד", "התחתון", "טהורים"]) ∧
    (drippingPure false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 40).take 5 = ["אמר", "רב", "יוסף", "בניתזין", "בכל"]) ∧
    (drippingPure l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RainOnAZavAndOneImpure

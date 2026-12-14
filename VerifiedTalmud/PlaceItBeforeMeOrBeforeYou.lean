import VerifiedTalmud.Catalog
/-! 81b:6–7. The first flag marks “place it before me”, the second “place it before you”. “Before you” makes him neither an unpaid nor a paid bailee. On the contrary, his ruling implies that a plain “place it” makes him an unpaid bailee, though the Gemara concludes that no proof follows either way. -/
namespace Talmud.PlaceItBeforeMeOrBeforeYou
open Catalog

def paragraph6 : List String := ["שמור", "לי", "ואמר", "לו", "הנח", "לפני", "שומר", "חנם", "אמר", "רב", "הונא", "אמר", "לו", "הנח", "לפניך", "אינו", "לא", "שומר", "חנם", "ולא", "שומר", "שכר", "איבעיא", "להו", "הנח", "סתמא", "מאי", "ת\"ש", "שמור", "לי", "ואמר", "לו", "הנח", "לפני", "שומר", "חנם", "הא", "סתמא", "ולא", "כלום"]
def paragraph7 : List String := ["אדרבה", "מדאמר", "רב", "הונא", "הנח", "לפניך", "הוא", "דאינו", "לא", "שומר", "חנם", "ולא", "שומר", "שכר", "הא", "סתמא", "ש\"ח", "הוי", "אלא", "מהא", "ליכא", "למשמע", "מינה"]

def words : List String := paragraph6 ++ paragraph7
abbrev bailment (beforeMe beforeYou : Bool) := beforeMe || !beforeYou

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 5 = ["אמר", "רב", "הונא", "אמר", "לו"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 8).take 7 = ["אמר", "רב", "הונא", "אמר", "לו", "הנח", "לפניך"]) ∧
    (bailment m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 40).take 4 = ["אדרבה", "מדאמר", "רב", "הונא"]) ∧
    (bailment false false = true ∧ bailment true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlaceItBeforeMeOrBeforeYou

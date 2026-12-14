import VerifiedTalmud.Catalog
/-! 43a:13–14. Let c be the blemishes common to man and animal, m those stated only for man, and a those stated only for animals. Two full lists repeat the common ones. Let c be what was already stated and n the new matter, at least one item. -/
namespace Talmud.RepeatedPassageAddsSomething
open Catalog

def paragraph13 : List String := ["ולכתבינהו", "רחמנא", "כולהו", "בחד", "והנך", "דליתנהו", "באידך", "לכתוב", "רחמנא", "בבהמה", "והנך", "דליתנהו", "באידך", "לכתוב", "באדם", "וגרב", "וילפת", "הכא", "והכא", "ולילפי", "מהדדי"]
def paragraph14 : List String := ["אלא", "כתנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "כל", "פרשה", "שנאמרה", "ונשנית", "לא", "נשנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 23).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (c m a : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["ולכתבינהו", "רחמנא", "כולהו", "בחד"]) ∧
    ((c + m) + (c + a) = (c + m + a) + c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 11 = ["כל", "פרשה", "שנאמרה", "ונשנית", "לא", "נשנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]) ∧
    (1 ≤ n → c < c + n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RepeatedPassageAddsSomething

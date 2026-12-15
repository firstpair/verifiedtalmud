import VerifiedTalmud.Catalog
/-! 81b:10. The first flag says the item was left in the owner’s courtyard, the second that the owner said he himself would guard it. Permission to enter his courtyard meant only: sit and guard it yourself, so he is exempt. In the market “place it down” means “and I will guard it”, so he accepted the guarding. -/
namespace Talmud.SitAndGuardOrPlaceItAndIGuard
open Catalog

def words : List String := ["אי", "נמי", "עד", "כאן", "לא", "קאמר", "רבי", "התם", "אלא", "בחצרו", "דלעיולי", "רשותא", "קא", "בעי", "למשקל", "מיניה", "וכי", "יהיב", "ליה", "רשותא", "לעיולי", "תיב", "ונטר", "לך", "קאמר", "ליה", "אבל", "הכא", "הנח", "ואנא", "מנטרנא", "קאמר", "ליה", "דאי", "סלקא", "דעתך", "הנח", "ותיב", "ונטר", "קאמר", "ליה", "אי", "לאותבה", "רשותא", "בעי", "למשקל", "מיניה"]

abbrev liable (inHisCourtyard saidIGuard : Bool) : Bool := !inHisCourtyard && saidIGuard

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 2 = ["קאמר", "רבי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 21).take 5 = ["תיב", "ונטר", "לך", "קאמר", "ליה"]) ∧
    (liable true g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 28).take 5 = ["הנח", "ואנא", "מנטרנא", "קאמר", "ליה"]) ∧
    (liable false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SitAndGuardOrPlaceItAndIGuard

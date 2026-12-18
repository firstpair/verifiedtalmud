import VerifiedTalmud.Catalog
/-! 45a:6. Two drinking under poplars in Babylonia. Even one who fears the father consented. -/
namespace Talmud.CupOfWineUnderThePoplars
open Catalog

def words : List String := ["הנהו", "בי", "תרי", "דהוו", "קא", "שתו", "חמרא", "תותי", "ציפי", "בבבל", "שקל", "חד", "מינייהו", "כסא", "דחמרא", "יהב", "ליה", "לחבריה", "אמר", "מיקדשא", "לי", "ברתיך", "לברי", "אמר", "רבינא", "אפילו", "למאן", "דאמר", "חיישינן", "שמא", "נתרצה", "האב"]

abbrev concern2756 (fatherConsents : Bool) : Bool := fatherConsents

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 23).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 10 = ["הנהו", "בי", "תרי", "דהוו", "קא", "שתו", "חמרא", "תותי", "ציפי", "בבבל"]) ∧
    (concern2756 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 25).take 7 = ["אפילו", "למאן", "דאמר", "חיישינן", "שמא", "נתרצה", "האב"]) ∧
    (concern2756 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CupOfWineUnderThePoplars

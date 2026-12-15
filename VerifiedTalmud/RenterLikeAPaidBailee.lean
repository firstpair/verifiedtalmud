import VerifiedTalmud.Catalog
/-! 57b:8–9. Rabbi Yehuda says a renter is like a paid bailee; the flags mark a renter and Rabbi Yehuda’s view. Rabbi Yehuda is taken as Rabbi Yehuda bar Ilai. The renter claimed an armed bandit took the cow, and the thief found pays double to the renter, so an armed bandit counts as a thief; the flags mark that view and the bandit claim. -/
namespace Talmud.RenterLikeAPaidBailee
open Catalog

def paragraph8 : List String := ["סברוה", "כרבי", "יהודה", "דאמר", "שוכר", "כנושא", "שכר", "דמי", "ומדקתני", "ואמר", "הריני", "משלם", "ואיני", "נשבע", "מכלל", "דאי", "בעי", "פטר", "ליה", "נפשיה", "בשבועה"]
def paragraph9 : List String := ["ה\"ד", "כגון", "דקא", "טעין", "טענת", "לסטים", "מזויין", "וקתני", "ואח\"כ", "נמצא", "הגנב", "משלם", "תשלומי", "כפל", "לשוכר", "ש\"מ", "לסטים", "מזויין", "גנב", "הוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev paidBailee (renter yehudaView : Bool) : Bool := renter && yehudaView
abbrev doubleToRenter (banditIsThief claimedBandit : Bool) : Bool := banditIsThief && claimedBandit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["שוכר", "כנושא", "שכר", "דמי"]) ∧
    (paidBailee true true = true ∧ paidBailee r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 4 = ["לסטים", "מזויין", "גנב", "הוא"]) ∧
    (doubleToRenter true true = true ∧ doubleToRenter false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RenterLikeAPaidBailee

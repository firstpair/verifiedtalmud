import VerifiedTalmud.Catalog
/-! 28b:1, 28b:2, 28b:3, 28b:4. In Bar Padda’s account a redemption before cutting is followed by renewed sanctity, and redemption after cutting suffices. Ulla lets status expire at cutting. Count only a redemption after the cut. For an intact object after the condition is met, compare a single effective redemption with the repeated renewal before cutting in the second clause. Adopt his specified deadline of today. Compare survival at an intermediate time with survival once the day closes. Represent either fire or a strong wind by an expectation of loss. The teaching uses the outcome at the deadline even if the speaker expected destruction. -/
namespace Talmud.SaplingsAtTheDeadline
open Catalog

def paragraph1 : List String := ["אין", "להם", "פדיון:"]
def paragraph2 : List String := ["גמ׳", "וליתני", "קדושות", "ואין", "קדושות", "איידי", "דבעי", "למיתנא", "סיפא", "אין", "להם", "פדיון", "תנא", "נמי", "רישא", "יש", "להם", "פדיון"]
def paragraph3 : List String := ["היכי", "נדר", "אמר", "אמימר", "באומר", "אם", "אינן", "נקצצות", "היום", "ועבר", "היום", "ולא", "נקצצו", "אם", "כן", "למה", "לי", "למימר", "פשיטא", "לא", "צריכא", "כגון", "דאיכא", "זיקא", "נפישא"]
def paragraph4 : List String := ["והא", "קתני", "לה", "גבי", "טלית", "וטלית", "לשריפה", "קיימא", "[אין]", "כגון", "דאיכא", "דליקה", "הכא", "נמי", "דאיכא", "זיקא", "נפישא", "וסלקא", "דעתך", "דמסיק", "אדעתיה", "דלא", "מיתנצלן", "ומשום", "הכי", "קא", "נדר", "קא", "משמע", "לן:"]
def context28ap14 : List String := ["מתני׳", "הרי", "נטיעות", "האלו", "קרבן", "אם", "אינן", "נקצצות", "טלית", "זו", "קרבן", "אם", "אינה", "נשרפת", "יש", "להן", "פדיון", "הרי", "נטיעות", "האלו", "קרבן", "עד", "שיקצצו", "טלית", "זו", "קרבן", "עד", "שתשרף"]
def context28bp5 : List String := ["הרי", "נטיעות", "האלו", "קרבן", "כו':", "ולעולם", "אמר", "בר", "פדא", "פדאן", "חוזרות", "וקודשות", "פדאן", "חוזרות", "וקודשות", "עד", "שיקצצו", "נקצצו", "פודן", "פעם", "אחת", "ודיו", "ועולא", "אמר", "כיון", "שנקצצו", "שוב", "אין", "פודן"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4

def stillHoly (cut redeemed : Bool) := !cut || !redeemed
def attached (dayOver lost : Bool) := dayOver && !lost

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((context28bp5.drop 6).take 3 = ["אמר", "בר", "פדא"]) else
  if p = «ulla» then decide ((context28bp5.drop 22).take 2 = ["ועולא", "אמר"]) else
  if p = «amemar» then decide ((words.drop 23).take 2 = ["אמר", "אמימר"]) else
  false

theorem duration (c r : Bool) :
    (inPassage «bar-padda» = true ∧
     inPassage «ulla» = true ∧
     (context28ap14.drop 17).take 11 = ["הרי", "נטיעות", "האלו", "קרבן", "עד", "שיקצצו", "טלית", "זו", "קרבן", "עד", "שתשרף"] ∧
     (words.drop 0).take 3 = ["אין", "להם", "פדיון:"]) ∧
    (stillHoly c r ≠ (!c) ↔ c = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem language (r : Bool) :
    ((context28ap14.drop 5).take 9 = ["אם", "אינן", "נקצצות", "טלית", "זו", "קרבן", "אם", "אינה", "נשרפת"] ∧
     (words.drop 8).take 7 = ["איידי", "דבעי", "למיתנא", "סיפא", "אין", "להם", "פדיון"]) ∧
    (stillHoly false r ≠ (!r) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem deadline (l : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 25).take 9 = ["באומר", "אם", "אינן", "נקצצות", "היום", "ועבר", "היום", "ולא", "נקצצו"]) ∧
    (attached true l ≠ attached false l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem threat (l p : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 55).take 8 = ["כגון", "דאיכא", "דליקה", "הכא", "נמי", "דאיכא", "זיקא", "נפישא"]) ∧
    (attached true l ≠ (attached true l && !p) ↔ p = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.SaplingsAtTheDeadline

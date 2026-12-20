import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoChallengesToEstablishedStatus
/-! 9b:1, 9b:15. For Rabbi Yehuda’s report compare clearing the site by moving the material with requiring its destruction. Use the Niddah distinction with the initial event fixed. Where consumption would ensure removal, only one pattern separates the tests. Assume a possible matching of the two piles with the houses as in the two baskets. The answer treats the search itself as rabbinic since nullification suffices for the Torah requirement. Test the proposed restriction on using the matching presumption. -/
namespace Talmud.RemovalWithoutConsumption
open Catalog

def paragraph1 : List String := ["ובא", "כהן", "והציץ", "בו", "לידע", "אם", "זכר", "הוא", "אם", "נקבה", "היא", "ובא", "מעשה", "לפני", "חכמים", "וטיהרוהו", "מפני", "שחולדה", "וברדלס", "מצויין", "שם"]
def paragraph15 : List String := ["אימור", "דאמרינן", "שאני", "אומר"]
def context9ap11 : List String := ["ואין", "ספק", "מוציא", "מידי", "ודאי", "והתניא", "אמר", "ר'", "יהודה", "מעשה", "בשפחתו", "של", "מציק", "אחד", "ברימון", "שהטילה", "נפל", "לבור"]
def context9bp4 : List String := ["ואיבעית", "אימא", "התם", "ודאי", "וודאי", "הוא", "כיון", "דחולדה", "וברדלס", "מצויין", "שם", "ודאי", "גררוהו", "בההיא", "שעתא", "נהי", "דשיורי", "משיירא", "מיגרר", "מיהת", "ודאי", "גררום", "בההיא", "שעתא", "(לישנא", "אחרינא", "נהי", "דודאי", "אכלום", "לא", "אמרינן", "ודאי", "גררוהו", "לחורייהו", "אמרינן)"]
def context9bp14 : List String := ["דתנן", "שתי", "קופות", "אחת", "של", "חולין", "ואחת", "של", "תרומה", "ולפניהם", "שני", "סאין", "אחד", "של", "חולין", "ואחד", "של", "תרומה", "ונפלו", "אלו", "לתוך", "אלו", "מותרין", "שאני", "אומר", "חולין", "לתוך", "חולין", "נפלו", "ותרומה", "לתוך", "תרומה", "נפלה"]
def context10ap1 : List String := ["בתרומה", "דרבנן", "בחמץ", "דאורייתא", "מי", "אמרינן", "אטו", "בדיקת", "חמץ", "דאורייתא", "דרבנן", "היא", "דמדאוריי'", "בביטול", "בעלמא", "סגי", "ליה"]
def words : List String := paragraph1 ++ paragraph15

open TwoChallengesToEstablishedStatus
def allowMatching (rabbinic fitting : Bool) := rabbinic && fitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context9ap11.drop 8).take 2 = ["יהודה", "מעשה"]) else
  false

theorem movement (c m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context9bp4.drop 26).take 9 = ["נהי", "דודאי", "אכלום", "לא", "אמרינן", "ודאי", "גררוהו", "לחורייהו", "אמרינן)"] ∧
     (words.drop 15).take 6 = ["וטיהרוהו", "מפני", "שחולדה", "וברדלס", "מצויין", "שם"]) ∧
    ((c = true → m = true) → (unresolved true m ≠ unresolved true c ↔ m = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem twoBaskets (f r : Bool) :
    ((context9bp14.drop 25).take 8 = ["חולין", "לתוך", "חולין", "נפלו", "ותרומה", "לתוך", "תרומה", "נפלה"] ∧
     (context10ap1.drop 6).take 6 = ["אטו", "בדיקת", "חמץ", "דאורייתא", "דרבנן", "היא"] ∧
     (words.drop 21).take 4 = ["אימור", "דאמרינן", "שאני", "אומר"]) ∧
    (allowMatching true f ≠ allowMatching r f ↔ f = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.RemovalWithoutConsumption

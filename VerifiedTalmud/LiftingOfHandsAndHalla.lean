import VerifiedTalmud.Catalog
/-! 25a:5–6. By lifting hands in Babylonia, eating ḥalla in Syria, and taking gifts in large cities. The first flag is lifting hands in Babylonia; the second eating ḥalla in Syria. Ḥalla nowadays is rabbinic, teruma is Torah law, and one may still promote from rabbinic ḥalla to Torah teruma. The first flag is lifting hands in Babylonia; the second eating ḥalla in Syria. -/
namespace Talmud.LiftingOfHandsAndHalla
open Catalog

def paragraph5 : List String := ["ת\"ש", "חזקה", "לכהונה", "נשיאות", "כפים", "בבבל", "ואכילת", "חלה", "בסוריא", "וחילוק", "מתנות", "בכרכין", "קתני", "מיהת", "נשיאות", "כפים", "מאי", "לאו", "ליוחסין", "לא", "לתרומה"]
def paragraph6 : List String := ["והא", "דומיא", "דאכילת", "חלה", "קתני", "מה", "אכילת", "חלה", "ליוחסין", "אף", "נשיאות", "כפים", "ליוחסין", "לא", "אכילת", "חלה", "גופה", "לתרומה", "קסבר", "חלה", "בזמן", "הזה", "דרבנן", "ותרומה", "דאורייתא", "ומסקינן", "מחלה", "דרבנן", "לתרומה", "דאורייתא", "וכדאפיך", "להו", "רב", "הונא", "בריה", "דרב", "יהושע", "לרבנן"]

def words : List String := paragraph5 ++ paragraph6
abbrev status (handsInBabylonia hallaInSyria : Bool) : Bool := handsInBabylonia || hallaInSyria

theorem textualCase (n h : Bool) :
    ((words.drop 1).take 8 = ["חזקה", "לכהונה", "נשיאות", "כפים", "בבבל", "ואכילת", "חלה", "בסוריא"]) ∧
    (status true h = true ∧ status n true = true ∧ status false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

theorem consequence (k : Bool) :
    ((words.drop 46).take 5 = ["ומסקינן", "מחלה", "דרבנן", "לתרומה", "דאורייתא"]) ∧
    (status false true = true ∧ status k false = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.LiftingOfHandsAndHalla

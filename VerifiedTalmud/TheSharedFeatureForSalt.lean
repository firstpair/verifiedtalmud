import VerifiedTalmud.Catalog
/-! 20a:6–7, 20a:16–17, 20a:19–20. Compare needing an accompanying item with enabling another part. Blood enables yet is specifically excluded. Holding the exclusion fixed, changing the fuel requirement matters only for other items. Compare shared use of wood with the alternative of a distinct item such as frankincense. The continuation places the latter in the same vessel. The wood test can extend beyond that narrower condition. The bowls of frankincense enable bread and therefore survive both tests. The response treats the express exclusion as supporting the wider rule. Identify exactly the additional items it can reach. -/
namespace Talmud.TheSharedFeatureForSalt
open Catalog

def paragraph6 : List String := ["ת\"ל", "מנחה", "מה", "מנחה", "מיוחדת", "שאחרים", "באין", "חובה", "לה", "אף", "כל", "שאחרים", "באין", "חובה", "לה"]
def paragraph7 : List String := ["אי", "מה", "מנחה", "מיוחדת", "שמתרת", "אף", "כל", "שמתיר", "אביא", "דם", "שמתיר", "ת\"ל", "מעל", "מנחתך", "ולא", "מעל", "דמך"]
def paragraph16 : List String := ["אחרים", "דבאין", "חובה", "לה", "מאי", "ניהו", "עצים", "אף", "כל", "עצים"]
def paragraph17 : List String := ["אימא", "(אחרים", "דבאין", "חובה", "לה", "ניהו)", "לבונה", "ואייתי", "דם", "דאיכא", "נסכים", "נסכים", "בהדי", "אימורין", "הוא", "דאתו", "מ\"ט", "אכילה", "ושתיה", "אדרבה", "כפרה", "ושמחה"]
def paragraph19 : List String := ["ואימא", "מה", "הפרט", "מפורש", "שאחרים", "באין", "חובה", "לה", "ומתרת", "אף", "כל", "שאחרים", "באין", "חובה", "לה", "ומתרת", "ומאי", "ניהו", "לבונה", "הבאה", "בבזיכין", "דשריא", "לחם", "אבל", "מידי", "אחרינא", "לא"]
def paragraph20 : List String := ["מדאיצטריך", "מעל", "מנחתך", "ולא", "מעל", "דמך", "מכלל", "דהנך", "כולהו", "אתו", "בחד", "צד"]
def context20ap15 : List String := ["הדר", "אמר", "על", "כל", "קרבנך", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "שאחרים", "באין", "חובה", "לה", "אף", "כל", "שאחרים", "באין", "חובה", "לה"]
def context20ap18 : List String := ["אלא", "לבונה", "באה", "עמה", "בכלי", "אחד", "[נסכים", "אין", "באין", "בכלי", "אחד]", "אבל", "עצים", "כי", "היכי", "דמתכשרא", "בהו", "מנחה", "הכי", "מתכשרא", "בהו", "כולהו", "קרבנות"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph16 ++ paragraph17 ++ paragraph19 ++ paragraph20

def proposed (requiresOther permitsFood demandBoth : Bool) :=
  requiresOther && (!demandBoth || permitsFood)
def salted (wood blood : Bool) := wood && !blood

theorem twoCandidates (b : Bool) :
    ((context20ap15.drop 7).take 9 = ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"] ∧
     (words.drop 2).take 7 = ["מה", "מנחה", "מיוחדת", "שאחרים", "באין", "חובה", "לה"] ∧
     (words.drop 26).take 6 = ["ת\"ל", "מעל", "מנחתך", "ולא", "מעל", "דמך"]) ∧
    (salted true b ≠ salted false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem fuel (w f : Bool) :
    ((context20ap18.drop 11).take 12 = ["אבל", "עצים", "כי", "היכי", "דמתכשרא", "בהו", "מנחה", "הכי", "מתכשרא", "בהו", "כולהו", "קרבנות"] ∧
     (words.drop 32).take 7 = ["אחרים", "דבאין", "חובה", "לה", "מאי", "ניהו", "עצים"] ∧
     (words.drop 53).take 5 = ["נסכים", "בהדי", "אימורין", "הוא", "דאתו"]) ∧
    (proposed w true false ≠ proposed f true false ↔ w ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

theorem singleFeature (w e : Bool) :
    ((words.drop 82).take 9 = ["לבונה", "הבאה", "בבזיכין", "דשריא", "לחם", "אבל", "מידי", "אחרינא", "לא"] ∧
     (words.drop 97).take 6 = ["מכלל", "דהנך", "כולהו", "אתו", "בחד", "צד"]) ∧
    (proposed w e false ≠ proposed w e true ↔ w = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

end Talmud.TheSharedFeatureForSalt

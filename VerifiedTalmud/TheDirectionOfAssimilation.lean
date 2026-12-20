import VerifiedTalmud.Catalog
/-! 23b:21. Under a spice majority Rabbi Ḥanina follows the minority’s capacity to resemble the majority, and Rav Ḥisda tests the converse. Grant the stated resemblance of spoiled bread to seasoning. Given the claimed one-way resemblance, disagreement about preserving the designation of matza requires a spice majority. The answer instead takes the bread itself to be the majority. -/
namespace Talmud.TheDirectionOfAssimilation
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "בתר", "בטל", "אזלינן", "בטיל", "הוי", "כמבטל", "דלכי", "מעפשא", "הוי", "לה", "כתבלין", "אלא", "למאן", "דאמר", "בתר", "מבטל", "אזלינן", "תבלין", "מי", "קא", "הוו", "מצה"]
def context23bp5 : List String := ["ובהא", "קא", "מיפלגי", "דרב", "חסדא", "סבר", "בתר", "מבטל", "אזלינן"]
def context23bp6 : List String := ["ור'", "חנינא", "סבר", "בתר", "בטל", "אזלינן"]
def context23bp20 : List String := ["ת\"ש", "תיבלה", "בקצח", "בשומשמין", "ובכל", "מיני", "תבלין", "כשרה", "מצה", "היא", "אלא", "שנקראת", "מצה", "מתובלת", "קא", "סלקא", "דעתך", "דאפיש", "לה", "תבלין", "טפי", "ממצה"]
def context23bp22 : List String := ["הכא", "במאי", "עסקינן", "דלא", "אפיש", "לה", "תבלין", "דרובה", "מצה", "היא", "ולא", "בטלה", "דיקא", "נמי", "דקתני", "מצה", "היא", "אלא", "שנקראת", "מצה", "מתובלת", "ש\"מ"]


def protectedBread (spiceMajority followMinority breadLikeSpice spiceLikeBread : Bool) :=
  !spiceMajority || (if followMinority then breadLikeSpice else spiceLikeBread)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context23bp5.drop 3).take 2 = ["דרב", "חסדא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context23bp6.drop 1).take 2 = ["חנינא", "סבר"]) else
  false

theorem asymmetry (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (context23bp20.drop 14).take 8 = ["קא", "סלקא", "דעתך", "דאפיש", "לה", "תבלין", "טפי", "ממצה"] ∧
     (words.drop 3).take 11 = ["בתר", "בטל", "אזלינן", "בטיל", "הוי", "כמבטל", "דלכי", "מעפשא", "הוי", "לה", "כתבלין"] ∧
     (words.drop 20).take 5 = ["תבלין", "מי", "קא", "הוו", "מצה"]) ∧
    (protectedBread true true true b ≠ protectedBread true false true b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem majority (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (context23bp22.drop 7).take 5 = ["דרובה", "מצה", "היא", "ולא", "בטלה"] ∧
     (words.drop 20).take 5 = ["תבלין", "מי", "קא", "הוו", "מצה"]) ∧
    (protectedBread m true true false ≠ protectedBread m false true false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheDirectionOfAssimilation

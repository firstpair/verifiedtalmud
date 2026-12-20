import VerifiedTalmud.Catalog
/-! 108a:17, 108a:21–22, 108a:23, 108a:24. Use the two contrasting cases of ordinary purpose by one person and sacred purpose by two. Liability for one act does not entail liability for the other. In the discussion of the repeated expression for a man, distinguish an inclusion of ordinary purpose for slaughter from an inclusion of joint offering. For sacred purpose, change only participation. The restriction to one slaughterer makes the joint case the sole difference. Model the proposed exclusions from excision for unwitting, coerced or mistaken action in a case already within the offense. The continuation also asks whether slaughter needs these exclusions. -/
namespace Talmud.OppositeStringenciesOutside
open Catalog

def paragraph17 : List String := ["מתני׳", "חומר", "בשחיטה", "מבעלייה", "ובעלייה", "מבשחיטה"]
def paragraph21 : List String := ["גמ׳", "מאי", "שנא", "המעלה", "להדיוט", "דפטור", "דכתיב", "(ויקרא", "יז,", "ד)", "לה'", "בשחיטה", "נמי", "הכתיב", "לה'"]
def paragraph22 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "יז,", "ג)", "איש", "איש", "גבי", "העלאה", "נמי", "כתיב", "איש", "איש", "מיבעי", "ליה", "לשנים", "שהעלו", "באבר", "חייבין"]
def paragraph23 : List String := ["אי", "הכי", "ה\"נ", "מיבעי", "ליה", "לשנים", "שאחזו", "בסכין", "ושחטו", "שחייבין", "שאני", "התם", "דאמר", "קרא", "ההוא", "אחד", "ולא", "שנים"]
def paragraph24 : List String := ["אי", "הכי", "גבי", "העלאה", "נמי", "הא", "כתיב", "ההוא", "מיבעי", "ליה"]
def context108ap18 : List String := ["חומר", "בשחיטה", "שהשוחט", "להדיוט", "חייב", "והמעלה", "להדיוט", "פטור", "חומר", "בעלייה", "שנים", "שאחזו", "בסכין", "ושחטו", "פטורים", "אחזו", "באבר", "והעלו", "חייבין"]
def context108bp1 : List String := ["למעוטי", "שוגג", "אנוס", "ומוטעה", "אי", "הכי", "הכא", "נמי", "מיבעי", "למעוטי", "אנוס", "שוגג", "ומוטעה"]
def words : List String := paragraph17 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24

def slaughter (joint : Bool) := !joint
def raiseUp (ordinary : Bool) := !ordinary
def penalty (violation unwitting compelled mistaken : Bool) :=
  violation && !(unwitting || compelled || mistaken)

theorem neitherDominates :
    ((context108ap18.drop 2).take 6 = ["שהשוחט", "להדיוט", "חייב", "והמעלה", "להדיוט", "פטור"] ∧
     (context108ap18.drop 10).take 9 = ["שנים", "שאחזו", "בסכין", "ושחטו", "פטורים", "אחזו", "באבר", "והעלו", "חייבין"] ∧
     (words.drop 1).take 5 = ["חומר", "בשחיטה", "מבעלייה", "ובעלייה", "מבשחיטה"]) ∧
    (slaughter false = true ∧ raiseUp true = false ∧ slaughter true = false ∧ raiseUp false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem purpose (h : Bool) :
    ((context108ap18.drop 2).take 6 = ["שהשוחט", "להדיוט", "חייב", "והמעלה", "להדיוט", "פטור"] ∧
     (words.drop 7).take 5 = ["מאי", "שנא", "המעלה", "להדיוט", "דפטור"] ∧
     (words.drop 38).take 4 = ["לשנים", "שהעלו", "באבר", "חייבין"]) ∧
    (slaughter false ≠ raiseUp h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem jointAction (j : Bool) :
    ((context108ap18.drop 10).take 9 = ["שנים", "שאחזו", "בסכין", "ושחטו", "פטורים", "אחזו", "באבר", "והעלו", "חייבין"] ∧
     (words.drop 47).take 5 = ["לשנים", "שאחזו", "בסכין", "ושחטו", "שחייבין"] ∧
     (words.drop 56).take 4 = ["ההוא", "אחד", "ולא", "שנים"]) ∧
    (slaughter j ≠ raiseUp false ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem otherExclusions (u c m : Bool) :
    ((context108bp1.drop 0).take 4 = ["למעוטי", "שוגג", "אנוס", "ומוטעה"] ∧
     (words.drop 60).take 10 = ["אי", "הכי", "גבי", "העלאה", "נמי", "הא", "כתיב", "ההוא", "מיבעי", "ליה"]) ∧
    (penalty true u c m = false ↔ u = true ∨ c = true ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases c <;> cases m <;> decide

end Talmud.OppositeStringenciesOutside

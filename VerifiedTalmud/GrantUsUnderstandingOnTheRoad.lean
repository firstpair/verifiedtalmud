import VerifiedTalmud.Catalog
/-! 30a:3–5. It is framed by the first three and last three blessings, so he need not, unlike one who said the brief prayer. The first flag marks that frame. The halakha: “Grant us understanding” standing; the brief prayer standing or walking. The first flag marks “Grant us understanding”. -/
namespace Talmud.GrantUsUnderstandingOnTheRoad
open Catalog

def paragraph3 : List String := ["רב", "חסדא", "ורב", "ששת", "הוו", "קאזלי", "באורחא", "קם", "רב", "חסדא", "וקא", "מצלי", "א\"ל", "רב", "ששת", "לשמעיה", "מאי", "קא", "עביד", "רב", "חסדא", "אמר", "ליה", "קאי", "ומצלי", "א\"ל", "אוקמן", "נמי", "לדידי", "ואצלי", "מהיות", "טוב", "אל", "תקרא", "רע."]
def paragraph4 : List String := ["מאי", "איכא", "בין", "הביננו", "לתפלה", "קצרה", "הביננו", "בעי", "לצלויי", "ג'", "קמייתא", "וג'", "בתרייתא", "וכי", "מטי", "לביתיה", "לא", "בעי", "למהדר", "לצלויי", "בתפלה", "קצרה", "לא", "בעי", "לצלויי", "לא", "ג'", "קמייתא", "ולא", "ג'", "בתרייתא", "וכי", "מטי", "לביתיה", "בעי", "למהדר", "לצלויי"]
def paragraph5 : List String := ["והלכתא", "הביננו", "מעומד", "תפלה", "קצרה", "בין", "מעומד", "בין", "מהלך:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev repeatAtHome (framedBySix reachedHome : Bool) := !framedBySix && reachedHome
abbrev mayWalk (havinenu briefPrayer : Bool) := briefPrayer && !havinenu

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["רב", "חסדא", "ורב"]) else
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["ששת", "הוו"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 48).take 6 = ["וכי", "מטי", "לביתיה", "לא", "בעי", "למהדר"]) ∧
    (repeatAtHome true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 75).take 5 = ["תפלה", "קצרה", "בין", "מעומד", "בין"]) ∧
    (mayWalk true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GrantUsUnderstandingOnTheRoad

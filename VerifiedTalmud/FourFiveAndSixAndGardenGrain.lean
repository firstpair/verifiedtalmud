import VerifiedTalmud.Catalog
/-! 28a:1, 28a:13–14. Use Abaye’s three stated counts as the baseline. One additional independent prohibition for the aquatic case would give the ant’s five instead of four. The challenge denies that a regional preference fixes general edibility. The answer across the page specifies garden growth, taken to be ordinary food. -/
namespace Talmud.FourFiveAndSixAndGardenGrain
open Catalog

def paragraph1 : List String := ["אכל", "פוטיתא", "לוקה", "ארבע", "נמלה", "לוקה", "חמש", "צירעה", "לוקה", "שש", "ואם", "איתא", "פוטיתא", "נמי", "לילקי", "משום", "השרץ", "השורץ", "על", "הארץ"]
def paragraph13 : List String := ["ובבל", "הויא", "רובא", "דעלמא", "והתניא", "הפול", "והשעורה", "והתילתן", "שזרען", "לירק", "בטלה", "דעתו", "אצל", "כל", "אדם", "לפיכך", "זרען", "חייב", "וירקן", "פטור", "השחליים", "והגרגיר", "שזרען", "לירק", "מתעשרין", "ירק", "וזרע", "זרען", "לזרע", "מתעשרין", "זרע", "וירק"]
def paragraph14 : List String := ["כי", "קאמר", "רב"]

def words : List String := paragraph1 ++ paragraph13 ++ paragraph14
def context27bp18 : List String := ["ומי", "אמר", "אביי", "דגים", "גידולי", "קרקע", "נינהו", "והאמר", "אביי"]
def context28ap14 : List String := ["כי", "קאמר", "רב"]
def context28bp1 : List String := ["בדגנונייתא"]
def series (water land wing : Bool) := (if water then 4 else if land then 5 else 0) + (if wing then 1 else 0)
def normallyEdible (garden regionalOnly : Bool) := garden && !regionalOnly
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context27bp18.drop 7).take 2 = ["והאמר", "אביי"]) else
  if p = «rav» then decide ((context28ap14.drop 1).take 2 = ["קאמר", "רב"]) else
  false

theorem counts  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 10 = ["אכל", "פוטיתא", "לוקה", "ארבע", "נמלה", "לוקה", "חמש", "צירעה", "לוקה", "שש"]) ∧
    (series true false false + 1 = series false true false ∧ series false true true = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem gardens  :
    (inPassage «rav» = true ∧
     (words.drop 20).take 4 = ["ובבל", "הויא", "רובא", "דעלמא"] ∧
     (words.drop 52).take 3 = ["כי", "קאמר", "רב"]) ∧
    (((context28bp1.drop 0).take 1 = ["בדגנונייתא"]) ∧ (normallyEdible false true = false ∧ normallyEdible true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourFiveAndSixAndGardenGrain

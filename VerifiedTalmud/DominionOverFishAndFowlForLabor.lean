import VerifiedTalmud.Catalog
/-! 59b:16–19. The first flag marks driving a cart, the second threshing. Raḥava asked about one who drove a cart with a goat and a fish, so fish can serve for labor, and “dominion over the fish of the sea” need not mean eating them. The flags are as before. Rabba bar Rav Huna asked about threshing with geese and chickens according to Rabbi Yosei son of Rabbi Yehuda, so birds too can serve for labor; an animal that neither drives nor threshes is not used for labor. -/
namespace Talmud.DominionOverFishAndFowlForLabor
open Catalog

def paragraph16 : List String := ["מיתיבי", "(בראשית", "א,", "כו)", "ורדו", "בדגת", "הים", "מאי", "לאו", "לאכילה", "לא", "למלאכה"]
def paragraph17 : List String := ["ודגים", "בני", "מלאכה", "נינהו", "אין", "כדרחבה", "דבעי", "רחבה", "הנהיג", "בעיזא", "ושיבוטא", "מאי"]
def paragraph18 : List String := ["ת\"ש", "(בראשית", "א,", "כו)", "ובעוף", "השמים", "מאי", "לאו", "לאכילה", "לא", "למלאכה"]
def paragraph19 : List String := ["ועופות", "בני", "מלאכה", "נינהו", "אין", "כדבעי", "רבה", "בר", "רב", "הונא", "דש", "באווזין", "ותרנגולין", "לר'", "יוסי", "ברבי", "יהודה", "מאי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev usedForLabor (drives threshes : Bool) : Bool := drives || threshes

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 19).take 1 = ["רחבה"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 41).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 49).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 20).take 4 = ["הנהיג", "בעיזא", "ושיבוטא", "מאי"]) ∧
    (usedForLabor true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 45).take 3 = ["דש", "באווזין", "ותרנגולין"]) ∧
    (usedForLabor false true = true ∧ usedForLabor false false = false ∧ usedForLabor d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DominionOverFishAndFowlForLabor

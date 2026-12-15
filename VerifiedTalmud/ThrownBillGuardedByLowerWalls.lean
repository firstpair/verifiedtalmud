import VerifiedTalmud.Catalog
/-! 79a:6–7. The first flag marks Rabbi’s view, the second that the object is caught in the air within the walls. Rabbi Abba asks Ulla whether the ruling follows Rabbi, for whom an object caught in the air counts as placed there. Plain Rabbi is Rabbi Yehuda HaNasi. The first flag marks that the bill is guarded by the lower walls, the second Rabbi’s view. Ulla answers that even the Rabbis disagree with Rabbi only about Shabbat; here what matters is that the bill is guarded, and it is. -/
namespace Talmud.ThrownBillGuardedByLowerWalls
open Catalog

def paragraph6 : List String := ["א\"ל", "ר'", "אבא", "לעולא", "כמאן", "כרבי", "דאמר", "קלוטה", "כמי", "שהונחה", "דמיא"]
def paragraph7 : List String := ["א\"ל", "אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "אלא", "לענין", "שבת", "אבל", "הכא", "משום", "אינטורי", "הוא", "והא", "קא", "מינטר"]

def words : List String := paragraph6 ++ paragraph7
abbrev restsInAir (rabbi caughtInAir : Bool) := rabbi && caughtInAir
abbrev divorced (guarded _rabbiView : Bool) : Bool := guarded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 2 = ["ר'", "אבא"]) else
  if p = «ulla» then decide ((words.drop 3).take 1 = ["לעולא"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["כרבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 7 = ["כמאן", "כרבי", "דאמר", "קלוטה", "כמי", "שהונחה", "דמיא"]) ∧
    (restsInAir true true = true ∧ restsInAir false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 25).take 8 = ["אבל", "הכא", "משום", "אינטורי", "הוא", "והא", "קא", "מינטר"]) ∧
    (divorced true r = true ∧ divorced false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThrownBillGuardedByLowerWalls

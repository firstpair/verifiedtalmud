import VerifiedTalmud.Catalog
/-! 28b:20–22. The flags mark that the addition is outside its time and that the ruling follows Rabbi Yehoshua as the Gemara suggests. On that view one transgresses even outside the time. The flags mark that another occasion may come the same day and that the act is then obligatory. With blood the priest must sprinkle, so the whole day is its time; the blessing of another congregation is optional. -/
namespace Talmud.WholeDayIsItsTime
open Catalog

def paragraph20 : List String := ["[ממאי]", "דלמא", "קסבר", "ר'", "יהושע", "מצות", "עובר", "עליהן", "אפי'", "שלא", "בזמנן"]
def paragraph21 : List String := ["אנן", "הכי", "קאמרינן", "רב", "שמן", "בר", "אבא", "מ\"ט", "שביק", "מתני'", "ומותיב", "מברייתא", "לותיב", "ממתניתין", "מתניתין", "מ\"ט", "לא", "מותיב", "כיון", "דאילו", "מתרמי", "ליה", "בוכרא", "אחרינא", "בעי", "מזה", "מיניה", "כוליה", "יומא", "זמניה", "הוא", "ברייתא", "נמי", "כיון", "דאי", "מתרמי", "צבורא", "אחרינא", "הדר", "מברך", "כוליה", "יומא", "זמניה"]
def paragraph22 : List String := ["ורב", "שמן", "בר", "אבא", "התם", "לא", "סגי", "דלא", "יהיב", "הכא", "אי", "בעי", "מברך", "אי", "בעי", "לא", "מברך"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev transgressesAdding (outsideTime yehoshuaView : Bool) : Bool := yehoshuaView || !outsideTime
abbrev wholeDayTime (anotherMayCome obligatory : Bool) : Bool := anotherMayCome && obligatory

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 3).take 2 = ["ר'", "יהושע"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 54).take 4 = ["ורב", "שמן", "בר", "אבא"]) else
  false

theorem textualCase (o y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 5).take 3 = ["מצות", "עובר", "עליהן"]) ∧
    (transgressesAdding o y = false ↔ o = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases y <;> decide

theorem consequence (a o : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 58).take 5 = ["התם", "לא", "סגי", "דלא", "יהיב"]) ∧
    (wholeDayTime a o = true ↔ a = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.WholeDayIsItsTime

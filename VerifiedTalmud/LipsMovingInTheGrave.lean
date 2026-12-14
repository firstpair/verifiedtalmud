import VerifiedTalmud.Catalog
/-! 31b:11–12. The flags mark that the dead man is a Torah scholar and that a teaching is said in his name. Like a pile of grapes that flows when touched, his lips move. The flags mark that it belongs to orphans and that it has been slaughtered. Orphans may sell it alive; once slaughtered, its meat is not sold but its price is folded into the hide, fat, sinews and horns. -/
namespace Talmud.LipsMovingInTheGrave
open Catalog

def paragraph11 : List String := ["ואמר", "רבי", "יצחק", "בר", "זעירי", "מאי", "קראה", "(שיר", "השירים", "ז", "י)", "וחכך", "כיין", "הטוב", "הולך", "לדודי", "למישרים", "דובב", "שפתי", "ישנים", "ככומר", "של", "ענבים", "מה", "כומר", "של", "ענבים", "כיון", "דאדם", "נוגע", "בו", "דובב", "אף", "תלמידי", "חכמים", "כיון", "שאדם", "אומר", "דבר", "שמועה", "מפיו", "דובבות", "שפתיו", "בקבר"]
def paragraph12 : List String := ["מאי", "ברייתא", "דתניא", "מעשר", "בהמה", "של", "יתומים", "מוכרין", "אותו", "ומעשר", "בהמה", "ששחטו", "מבליעו", "בעורו", "בחלבו", "ובגידו", "ובקרניו"]

def words : List String := paragraph11 ++ paragraph12
abbrev lipsMove (scholar quotedByName : Bool) : Bool := scholar && quotedByName
abbrev soldDirectly (orphans slaughtered : Bool) : Bool := orphans && !slaughtered

theorem textualCase (s q : Bool) :
    ((words.drop 41).take 3 = ["דובבות", "שפתיו", "בקבר"]) ∧
    (lipsMove true true = true ∧ lipsMove false q = false ∧ lipsMove s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

theorem consequence (o : Bool) :
    ((words.drop 47).take 6 = ["מעשר", "בהמה", "של", "יתומים", "מוכרין", "אותו"]) ∧
    (soldDirectly true false = true ∧ soldDirectly o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LipsMovingInTheGrave

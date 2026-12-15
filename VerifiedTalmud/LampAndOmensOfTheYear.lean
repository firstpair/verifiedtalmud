import VerifiedTalmud.Catalog
/-! 12a:10–12. The first flag marks a lamp that keeps burning in the ten days between Rosh HaShana and Yom Kippur, the second a windless house. If it keeps burning there, he will live out the year. The first flag says omens matter, the second that the foods are seen. Since omens matter, one should regularly see gourd, fenugreek, leeks, beets and dates at the new year. -/
namespace Talmud.LampAndOmensOfTheYear
open Catalog

def paragraph10 : List String := ["אמר", "רבי", "אמי", "האי", "מאן", "דבעי", "לידע", "אי", "מסיק", "שתיה", "אי", "לא", "ניתלי", "שרגא", "בעשרה", "יומי", "דבין", "ראש", "השנה", "ליום", "הכפורים", "בביתא", "דלא", "נשיב", "זיקא", "אי", "משיך", "נהוריה", "נידע", "דמסיק", "שתיה"]
def paragraph11 : List String := ["ומאן", "דבעי", "למיעבד", "בעיסקא", "ובעי", "למידע", "אי", "מצלח", "אי", "לא", "מצלח", "לירבי", "תרנגולא", "אי", "שמין", "ושפר", "מצלח"]
def paragraph12 : List String := ["האי", "מאן", "דבעי", "למיפק", "[לאורחא]", "ובעי", "למידע", "אי", "חזר", "ואתי", "לביתא", "אי", "לא", "ניקום", "בביתא", "דחברא", "אי", "חזי", "בבואה", "דבבואה", "לידע", "דהדר", "ואתי", "לביתא", "ולאו", "מלתא", "היא", "דלמא", "חלשא", "דעתיה", "ומיתרע", "מזליה", "אמר", "אביי", "השתא", "דאמרת", "סימנא", "מילתא", "היא", "[לעולם]", "יהא", "רגיל", "למיחזי", "בריש", "שתא", "קרא", "ורוביא", "כרתי", "וסילקא", "ותמרי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev yearOmen (lampLasts windless : Bool) : Bool := lampLasts && windless
abbrev omenWorth (signsMatter seen : Bool) : Bool := signsMatter && seen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אמי"]) else
  if p = «abaye» then decide ((words.drop 80).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 6 = ["אי", "משיך", "נהוריה", "נידע", "דמסיק", "שתיה"]) ∧
    (yearOmen true true = true ∧ yearOmen false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 82).take 5 = ["השתא", "דאמרת", "סימנא", "מילתא", "היא"]) ∧
    (omenWorth true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LampAndOmensOfTheYear

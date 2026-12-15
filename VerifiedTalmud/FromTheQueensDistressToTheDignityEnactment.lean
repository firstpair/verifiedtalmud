import VerifiedTalmud.Catalog
/-! 71a:5–8. The citation names Esther’s book and refers to the queen. Rav’s interpretation is introduced as a possible explanation, but the parallel case excludes an involuntary cause. For the utensils in the account compare the original selective practice with the uniform enactment. Test only the information revealed by the act. -/
namespace Talmud.FromTheQueensDistressToTheDignityEnactment
open Catalog

def paragraph5 : List String := ["בית", "שמאי", "אומרים", "[וכו']", "מאי", "טעמייהו", "דבית", "שמאי", "אי", "נימא", "משום", "דכתיב", "(אסתר", "ד,", "ד)", "ותתחלחל", "המלכה", "ואמר", "רב", "מלמד", "שפרסה", "נדה", "הכא", "נמי", "אגב", "ביעתותא", "דמלאכא", "דמותא", "חזיא", "והאנן", "תנן", "שחרדה", "מסלקת", "את", "הדמים", "הא", "לא", "קשיא", "פחדא", "צמית", "ביעתותא", "מרפיא"]
def paragraph6 : List String := ["אלא", "הא", "דתנן", "ב\"ש", "אומרים", "כל", "האנשים", "מתים", "זבין", "וב\"ה", "אומרים", "אין", "זב", "אלא", "מי", "שמת", "זב"]
def paragraph7 : List String := ["אקרי", "כאן", "מבשרו", "ולא", "מחמת", "אונסו"]
def paragraph8 : List String := ["אלא", "טעמא", "דב\"ש", "כדתניא", "בראשונה", "היו", "מטבילין", "כלים", "על", "גבי", "נדות", "מתות", "והיו", "נדות", "חיות", "מתביישות", "התקינו", "שיהו", "מטבילין", "על", "גבי", "כל", "הנשים", "מפני", "כבודן", "של", "נדות", "חיות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev voices := [«esther»,«rav»]
abbrev immerse (uniform relevant : Bool) := uniform || relevant

def inPassage (p : Person) : Bool :=
  if p = «esther» then decide ((words.drop 12).take 1 = ["(אסתר"]) else
  if p = «rav» then decide ((words.drop 18).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «esther» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 4 = ["ותתחלחל", "המלכה", "ואמר", "רב"] ∧
     (words.drop 61).take 4 = ["מבשרו", "ולא", "מחמת", "אונסו"]) ∧
    (voices.Nodup ∧ paragraph7.reverse.take 3 = ["אונסו","מחמת","ולא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «esther» = true ∧
     inPassage «rav» = true ∧
     (words.drop 81).take 12 = ["התקינו", "שיהו", "מטבילין", "על", "גבי", "כל", "הנשים", "מפני", "כבודן", "של", "נדות", "חיות"]) ∧
    (immerse u true = immerse u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.FromTheQueensDistressToTheDignityEnactment

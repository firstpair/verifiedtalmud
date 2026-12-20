import VerifiedTalmud.Catalog
/-! 5a:3, 5a:4–5. In the two proposed readings of the Rabbis in the dispute with Rabbi Dosa, a flow at an unexpected time has retrospective effect either way. The stricter reading extends it to the expected time. Under the reading transmitted by Rav Yehuda through Shmuel in the name of Rabbi Ḥanina ben Antigonos, only the cycle exception here allows a retrospective stain alongside a nonretroactive sighting. Exclude the separately mentioned child. -/
namespace Talmud.CycleAndStainAtTheExpectedTime
open Catalog

def paragraph3 : List String := ["כיון", "דאיכא", "לאוקומי", "לקולא", "ולחומרא", "לחומרא", "מוקמינן"]
def paragraph4 : List String := ["קתני", "שאם", "תראה", "שלא", "בשעת", "וסתה", "מטמאה", "מעת", "לעת", "טעמא", "דאשה", "שיש", "לה", "וסת", "הוא", "דפליגי", "רבנן", "בין", "כתמה", "לראייתה"]
def paragraph5 : List String := ["הא", "שאר", "נשים", "שאמרו", "חכמים", "דיין", "שעתן", "כתמן", "כראייתן"]
def context4bp19 : List String := ["נימא", "רבנן", "היא", "ולא", "רבי", "דוסא", "אפילו", "תימא", "רבי", "דוסא", "ע\"כ", "לא", "פליג", "רבי", "דוסא", "עלייהו", "דרבנן", "אלא", "בשעת", "וסתה", "אבל", "שלא", "בשעת", "וסתה", "מודי", "להו", "ומתניתין", "בשעת", "וסתה", "ור'", "דוסא", "היא"]
def context4bp17 : List String := ["אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דר'", "דוסא", "אלא", "שלא", "בשעת", "וסתה", "אבל", "בשעת", "וסתה", "מודו", "ליה", "ומתניתין", "בשעת", "וסתה", "ודברי", "הכל"]
def context5ap6 : List String := ["מני", "רבי", "חנינא", "בן", "אנטיגנוס", "היא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "חנינא", "בן", "אנטיגנוס", "כל", "הנשים", "כתמן", "טמא", "למפרע", "ונשים", "שאמרו", "חכמים", "דיין", "שעתן", "כתמן", "כראייתן", "חוץ", "מתינוקת", "שלא", "הגיע", "זמנה", "לראות", "שאפילו", "סדינין", "שלה", "מלוכלכין", "בדם", "אין", "חוששין", "לה"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

def retroactive (strict expected : Bool) := strict || !expected
def stainOnly (cycle otherException : Bool) := cycle && !otherException

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((context4bp19.drop 4).take 2 = ["רבי", "דוסא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context5ap6.drop 6).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context5ap6.drop 9).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((context5ap6.drop 11).take 5 = ["משום", "רבי", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem readings (e : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (context4bp17.drop 15).take 5 = ["אבל", "בשעת", "וסתה", "מודו", "ליה"] ∧
     (words.drop 0).take 7 = ["כיון", "דאיכא", "לאוקומי", "לקולא", "ולחומרא", "לחומרא", "מוקמינן"]) ∧
    (retroactive true e ≠ retroactive false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem comparison (c o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 24).take 3 = ["בין", "כתמה", "לראייתה"] ∧
     (words.drop 34).take 2 = ["כתמן", "כראייתן"]) ∧
    (stainOnly c o = true ↔ c = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

end Talmud.CycleAndStainAtTheExpectedTime

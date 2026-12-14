import VerifiedTalmud.Catalog
/-! 78b:18–20. Rabbi Elazar draws a verbal analogy from “the presence” in both verses: David’s seeking was the asking of the Urim before the Lord. The first flag marks the shared word; the second the seeking. Rabbi Elazar is taken to be the Amora Rabbi Elazar ben Pedat. He killed the priests of Nob, who supplied the Gibeonites with water and food, so the verse counts it as if he killed them. The first flag is a direct killing; the second the killing of those who sustained them. -/
namespace Talmud.SaulAndTheGibeonites
open Catalog

def paragraph18 : List String := ["מאי", "משמע", "א\"ר", "אלעזר", "אתיא", "פני", "פני", "כתיב", "הכא", "ויבקש", "דוד", "את", "פני", "ה'", "וכתיב", "התם", "(במדבר", "כז,", "כא)", "ושאל", "לו", "במשפט", "האורים", "לפני", "ה'"]
def paragraph19 : List String := ["ויאמר", "ה'", "אל", "שאול", "ואל", "בית", "הדמים", "על", "אשר", "המית", "הגבעונים", "אל", "שאול", "שלא", "נספד", "כהלכה", "ואל", "בית", "הדמים", "על", "אשר", "המית", "הגבעונים", "וכי", "היכן", "מצינו", "בשאול", "שהמית", "הגבעונים", "אלא", "מתוך", "שהרג", "נוב", "עיר", "הכהנים", "שהיו", "מספיקין", "להם", "מים", "ומזון", "מעלה", "עליו", "הכתוב", "כאילו", "הרגן"]
def paragraph20 : List String := ["קא", "תבע", "אל", "שאול", "שלא", "נספד", "כהלכה", "וקא", "תבע", "על", "אשר", "המית", "הגבעונים", "אין", "דאמר", "ריש", "לקיש", "מאי", "דכתיב", "(צפניה", "ב,", "ג)", "בקשו", "את", "ה'", "כל", "ענוי", "ארץ", "אשר", "משפטו", "פעלו", "באשר", "משפטו", "שם", "פעלו"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev viaUrim (sharedWord sought : Bool) := sharedWord && sought
abbrev culpable (killedDirectly killedProviders : Bool) := killedDirectly || killedProviders

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «king-david» then decide ((words.drop 9).take 2 = ["ויבקש", "דוד"]) else
  if p = «king-saul» then decide ((words.drop 27).take 2 = ["אל", "שאול"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 84).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 3 = ["אתיא", "פני", "פני"]) ∧
    (viaUrim true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 55).take 15 = ["מתוך", "שהרג", "נוב", "עיר", "הכהנים", "שהיו", "מספיקין", "להם", "מים", "ומזון", "מעלה", "עליו", "הכתוב", "כאילו", "הרגן"]) ∧
    (culpable k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SaulAndTheGibeonites

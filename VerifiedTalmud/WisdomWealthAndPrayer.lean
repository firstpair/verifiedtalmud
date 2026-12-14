import VerifiedTalmud.Catalog
/-! 70b:10–13. The first flag marks the effort advised, the second prayer for mercy. Many did the first and it did not help them. Rabbi Ḥiyya’s parable of the king’s table follows. Neither suffices without the other. The same pattern is then stated for wealth: trading in good faith together with prayer. -/
namespace Talmud.WisdomWealthAndPrayer
open Catalog

def paragraph10 : List String := ["שלשה", "דברי", "דרך", "ארץ", "מה", "יעשה", "אדם", "ויחכם", "אמר", "להן", "ירבה", "בישיבה", "וימעט", "בסחורה", "אמרו", "הרבה", "עשו", "כן", "ולא", "הועיל", "להם", "אלא", "יבקשו", "רחמים", "ממי", "שהחכמה", "שלו", "שנאמר", "(משלי", "ב,", "ו)", "כי", "ה'", "יתן", "חכמה", "מפיו", "דעת", "ותבונה"]
def paragraph11 : List String := ["תני", "ר'", "חייא", "משל", "למלך", "בשר", "ודם", "שעשה", "סעודה", "לעבדיו", "ומשגר", "לאוהביו", "ממה", "שלפניו"]
def paragraph12 : List String := ["מאי", "קמ\"ל", "דהא", "בלא", "הא", "לא", "סגיא"]
def paragraph13 : List String := ["מה", "יעשה", "אדם", "ויתעשר", "אמר", "להן", "ירבה", "בסחורה", "וישא", "ויתן", "באמונה", "אמרו", "לו", "הרבה", "עשו", "כן", "ולא", "הועילו", "אלא", "יבקש", "רחמים", "ממי", "שהעושר", "שלו", "שנאמר", "(חגי", "ב,", "ח)", "לי", "הכסף", "ולי", "הזהב"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev attains (effort prayer : Bool) := effort && prayer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 40).take 5 = ["חייא", "משל", "למלך", "בשר", "ודם"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 6 = ["הרבה", "עשו", "כן", "ולא", "הועיל", "להם"]) ∧
    (attains e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 54).take 5 = ["דהא", "בלא", "הא", "לא", "סגיא"]) ∧
    (attains false p = false ∧ attains true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WisdomWealthAndPrayer

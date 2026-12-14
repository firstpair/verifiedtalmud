import VerifiedTalmud.Catalog
/-! 14b:3–4. The flags record that the Design of the Chariot is being expounded and that the Divine Presence is with them. The flags record one who expounds well and one who fulfils well; Rabbi Elazar ben Arakh is praised as both, and Abraham is called fortunate in him. -/
namespace Talmud.DismountingForTheChariot
open Catalog

def paragraph3 : List String := ["מיד", "ירד", "רבן", "יוחנן", "בן", "זכאי", "מעל", "החמור", "ונתעטף", "וישב", "על", "האבן", "תחת", "הזית", "אמר", "לו", "רבי", "מפני", "מה", "ירדת", "מעל", "החמור", "אמר", "אפשר", "אתה", "דורש", "במעשה", "מרכבה", "ושכינה", "עמנו", "ומלאכי", "השרת", "מלוין", "אותנו", "ואני", "ארכב", "על", "החמור", "מיד", "פתח", "ר\"א", "בן", "ערך", "במעשה", "המרכבה", "ודרש", "וירדה", "אש", "מן", "השמים", "וסיבבה", "כל", "האילנות", "שבשדה", "פתחו", "כולן", "ואמרו", "שירה"]
def paragraph4 : List String := ["מה", "שירה", "אמרו", "(תהלים", "קמח,", "ז)", "הללו", "את", "ה'", "מן", "הארץ", "תנינים", "וכל", "תהומות", "עץ", "פרי", "וכל", "ארזים", "הללויה", "נענה", "מלאך", "מן", "האש", "ואמר", "הן", "הן", "מעשה", "המרכבה", "עמד", "רבן", "יוחנן", "ב\"ז", "ונשקו", "על", "ראשו", "ואמר", "ברוך", "ה'", "אלהי", "ישראל", "שנתן", "בן", "לאברהם", "אבינו", "שיודע", "להבין", "ולחקור", "ולדרוש", "במעשה", "מרכבה", "יש", "נאה", "דורש", "ואין", "נאה", "מקיים", "נאה", "מקיים", "ואין", "נאה", "דורש", "אתה", "נאה", "דורש", "ונאה", "מקיים", "אשריך", "אברהם", "אבינו", "שאלעזר", "בן", "ערך", "יצא", "מחלציך"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayRide (chariotExpounded presenceWithUs : Bool) := !(chariotExpounded && presenceWithUs)
abbrev praised (expoundsWell fulfilsWell : Bool) := expoundsWell && fulfilsWell

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 2).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «rabbi-elazar-b-arakh» then decide ((words.drop 41).take 2 = ["בן", "ערך"]) else
  if p = «abraham» then decide ((words.drop 100).take 2 = ["לאברהם", "אבינו"]) else
  false

theorem textualCase (e p : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-elazar-b-arakh» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 28).take 10 = ["ושכינה", "עמנו", "ומלאכי", "השרת", "מלוין", "אותנו", "ואני", "ארכב", "על", "החמור"]) ∧
    (mayRide e p = false ↔ e = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence (x f : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-elazar-b-arakh» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 119).take 5 = ["אתה", "נאה", "דורש", "ונאה", "מקיים"]) ∧
    (praised x f = true ↔ x = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases f <;> decide

end Talmud.DismountingForTheChariot

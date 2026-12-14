import VerifiedTalmud.Catalog
/-! 11a:8–10. The flags mark judgment by fire and by the sword; verses say God judges with fire and with the sword, so both were rejected and water remained. The first flag marks a flood on the whole world, the second a flood on one nation. God swore not to flood the world, but may still bring water on one nation. Rabbi Ḥama, son of Rabbi Ḥanina, expounds “let us deal wisely with them” in the first paragraph. -/
namespace Talmud.JudgedByWaterOnOneNation
open Catalog

def paragraph8 : List String := ["(שמות", "א,", "י)", "הבה", "נתחכמה", "לו", "להם", "מיבעי", "ליה", "א\"ר", "חמא", "ברבי", "חנינא", "באו", "ונחכם", "למושיען", "של", "ישראל"]
def paragraph9 : List String := ["במה", "נדונם", "נדונם", "באש", "כתיב", "(ישעיהו", "סו,", "טו)", "כי", "הנה", "ה'", "באש", "יבא", "וכתיב", "כי", "באש", "ה'", "נשפט", "וגו'", "בחרב", "כתיב", "[(ישעיהו", "סו,", "טז)", "ובחרבו", "את", "כל", "בשר]"]
def paragraph10 : List String := ["אלא", "בואו", "ונדונם", "במים", "שכבר", "נשבע", "הקב\"ה", "שאינו", "מביא", "מבול", "לעולם", "שנאמר", "(ישעיהו", "נד,", "ט)", "כי", "מי", "נח", "זאת", "לי", "וגו'", "והן", "אינן", "יודעין", "שעל", "כל", "העולם", "כולו", "אינו", "מביא", "אבל", "על", "אומה", "אחת", "הוא", "מביא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev usableMeans (fire sword : Bool) := !fire && !sword
abbrev floodPossible (wholeWorld oneNation : Bool) := !wholeWorld && oneNation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 10).take 3 = ["חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 20).take 2 = ["נדונם", "באש"]) ∧
    (usableMeans true s = false ∧ usableMeans f true = false ∧ usableMeans false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 70).take 12 = ["שעל", "כל", "העולם", "כולו", "אינו", "מביא", "אבל", "על", "אומה", "אחת", "הוא", "מביא"]) ∧
    (floodPossible true n = false ∧ floodPossible false true = true ∧ floodPossible false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.JudgedByWaterOnOneNation

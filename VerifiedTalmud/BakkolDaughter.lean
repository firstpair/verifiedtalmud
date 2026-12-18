import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BakkolDaughter
open Catalog
set_option autoImplicit false

def family (p : Person) (d n : Prop) := (p=«rabbi-meir» ∧ ¬d ∧ ¬n) ∨ (p=«rabbi-yehudah-b-ilai» ∧ d)

def attribution10 : List String := ["כתנאי", "(בראשית", "כד,", "א)", "וה'", "ברך", "את", "אברהם", "בכל", "מאי", "בכל", "רבי", "מאיר", "אומר", "שלא", "היתה", "לו", "בת", "רבי", "יהודה", "אומר", "שהיתה", "לו", "בת", "אחרים", "אומרים", "בת", "היתה", "לו", "לאברהם", "ובכל", "שמה", "רבי", "אלעזר", "המודעי", "אומר", "איצטגנינות", "היתה", "בלבו", "של", "אברהם", "אבינו", "שכל", "מלכי", "מזרח", "ומערב", "משכימין", "לפתחו", "רבי", "שמעון", "בן", "יוחי", "אומר", "אבן", "טובה", "היתה", "תלויה", "בצוארו", "של", "אברהם", "אבינו", "שכל", "חולה", "הרואה", "אותו", "מיד", "מתרפא", "ובשעה", "שנפטר", "אברהם", "אבינו", "מן", "העולם", "תלאה", "הקדוש", "ברוך", "הוא", "בגלגל", "חמה", "אמר", "אביי", "היינו", "דאמרי", "אינשי", "אידלי", "יומא", "אידלי", "קצירא"]

def participant (p : Person) : Bool :=
  if p = «abraham» then decide ((attribution10.drop 6).take 2 = ["את", "אברהם"]) else
  if p = «rabbi-elazar-hamodai» then decide ((attribution10.drop 32).take 3 = ["רבי", "אלעזר", "המודעי"]) else
  if p = «shimon-bar-yochai» then decide ((attribution10.drop 48).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem name (d n : Prop) (x : family «rabbi-meir» d n ∨ family «rabbi-yehudah-b-ilai» d n) (h : n) : (participant «abraham» = true ∧
     participant «rabbi-elazar-hamodai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (family «rabbi-yehudah-b-ilai» d n ∧ ¬ family «rabbi-meir» d n) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold family at *
  grind

theorem weaker (d : Prop) : (participant «abraham» = true ∧
     participant «rabbi-elazar-hamodai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((family «rabbi-yehudah-b-ilai» d False ∧ family «rabbi-yehudah-b-ilai» d True) ↔ d) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold family at *
  grind

end Talmud.BakkolDaughter

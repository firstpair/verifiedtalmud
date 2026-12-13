import VerifiedTalmud.Catalog
/-! 84a:6. Rabban Shimon ben Gamliel invokes Torah law. Rav invokes a reinforced rabbinic rule. For a rabbinic source, the two tests reach the same protection exactly with reinforcement. Adding reinforcement changes this protection test only when its source was not already biblical. -/
namespace Talmud.RavInheritanceReasons
open Catalog

def words : List String := ["אלא", "הלכה", "כרבן", "שמעון", "בן", "גמליאל", "דאמר", "אם", "מתה", "יירשנה", "ולאו", "מטעמיה", "דאילו", "רבן", "שמעון", "בן", "גמליאל", "סבר", "ירושת", "הבעל", "דאורייתא", "וכל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל", "ורב", "סבר", "ירושת", "הבעל", "דרבנן", "וחכמים", "עשו", "חיזוק", "לדבריהם", "כשל", "תורה"]

def protectedRule (biblical reinforced : Bool) := biblical || reinforced

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 29).take 1 = ["ורב"]) else
  if p = «rabban-shimon-b-gamliel» then decide ((words.drop 13).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 7).take 5 = ["אם", "מתה", "יירשנה", "ולאו", "מטעמיה"] ∧
     (words.drop 18).take 3 = ["ירושת", "הבעל", "דאורייתא"] ∧
     (words.drop 31).take 9 = ["ירושת", "הבעל", "דרבנן", "וחכמים", "עשו", "חיזוק", "לדבריהם", "כשל", "תורה"]) ∧
    (protectedRule true false = protectedRule false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 21).take 8 = ["וכל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל"] ∧
     (words.drop 34).take 6 = ["וחכמים", "עשו", "חיזוק", "לדבריהם", "כשל", "תורה"]) ∧
    (protectedRule b true ≠ protectedRule b false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavInheritanceReasons

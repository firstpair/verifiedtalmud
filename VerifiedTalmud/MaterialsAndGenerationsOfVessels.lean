import VerifiedTalmud.Catalog
/-! 28a:12–13, 28a:19. Model the requirement for a single worked piece in the gold case and the special talent weight as separate coordinates. Limit the alternative to acceptable metals. The later discussion distinguishes trumpets, for which the scrap and material conditions differ. Complete the baraita across the page. With the vessels otherwise fit, passing to a later generation changes usability exactly for the trumpets. -/
namespace Talmud.MaterialsAndGenerationsOfVessels
open Catalog

def paragraph12 : List String := ["זהב", "זהב", "נמי", "לעכב"]
def paragraph13 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "מן", "הגרוטאות", "פסולה", "משאר", "מיני", "מתכות", "כשרה", "היינו", "זהב", "זהב", "מקשה", "מקשה", "לדרשא", "אלא", "אי", "אמרת", "מן", "הגרוטאות", "כשרה", "משאר", "מיני", "מתכות", "פסולה", "זהב", "זהב", "מקשה", "מקשה", "מאי", "דרשת", "ביה"]
def paragraph19 : List String := ["תנו", "רבנן", "כל", "הכלים"]
def context28bp1 : List String := ["שעשה", "משה", "כשרים", "לו", "וכשרים", "לדורות", "חצוצרות", "כשרות", "לו", "ופסולות", "לדורות"]
def context28ap14 : List String := ["מאי", "דרשא", "דתניא", "(שמות", "כה,", "לט)", "ככר", "זהב", "טהור", "יעשה", "אותה", "את", "כל", "הכלים", "האלה", "באה", "זהב", "באה", "ככר", "אינה", "באה", "זהב", "אינה", "באה", "ככר", "(שמות", "כה,", "לא)", "גביעיה", "כפתוריה", "ופרחיה", "באה", "זהב", "באה", "גביעים", "כפתורים", "ופרחים", "אינה", "באה", "זהב", "אינה", "באה", "גביעים", "כפתורים", "ופרחים"]
def context28ap16 : List String := ["(במדבר", "ח,", "ד)", "וזה", "מעשה", "המנורה", "מקשה", "זהב", "באה", "זהב", "באה", "מקשה", "אינה", "באה", "זהב", "אינה", "באה", "מקשה"]
def context28ap17 : List String := ["מקשה", "דסיפא", "למאי", "אתא", "למעוטי", "חצוצרות", "דתניא", "חצוצרות", "היו", "באים", "מן", "העשת", "מן", "הכסף", "עשאם", "מן", "הגרוטאות", "כשרים", "משאר", "מיני", "מתכות", "פסולים"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph19

def lamp (gold solid : Bool) := (!gold || solid, gold)
def stillUsable (trumpet later : Bool) := !(trumpet && later)

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((context28bp1.drop 0).take 2 = ["שעשה", "משה"]) else
  false

theorem gold (g s : Bool) :
    ((context28ap14.drop 15).take 10 = ["באה", "זהב", "באה", "ככר", "אינה", "באה", "זהב", "אינה", "באה", "ככר"] ∧
     (context28ap16.drop 12).take 6 = ["אינה", "באה", "זהב", "אינה", "באה", "מקשה"] ∧
     (context28ap17.drop 14).take 8 = ["עשאם", "מן", "הגרוטאות", "כשרים", "משאר", "מיני", "מתכות", "פסולים"] ∧
     (words.drop 0).take 4 = ["זהב", "זהב", "נמי", "לעכב"] ∧
     (words.drop 9).take 7 = ["מן", "הגרוטאות", "פסולה", "משאר", "מיני", "מתכות", "כשרה"]) ∧
    ((lamp g s).1 = false ↔ (lamp g s).2 = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem trumpets (t : Bool) :
    (inPassage «moses» = true ∧
     (context28bp1.drop 6).take 5 = ["חצוצרות", "כשרות", "לו", "ופסולות", "לדורות"] ∧
     (words.drop 39).take 4 = ["תנו", "רבנן", "כל", "הכלים"]) ∧
    (stillUsable t true ≠ stillUsable t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MaterialsAndGenerationsOfVessels

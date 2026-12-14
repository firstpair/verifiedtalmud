import VerifiedTalmud.Catalog
/-! 129b:6–8. Shmuel lists the fourth, fourteenth and twenty-fourth of the month, each four past a multiple of ten; the fourth day of the week with fewer than four days after it in the month is a further case not modeled. The first flag marks that he ate wheat beforehand, the second that he let blood to cure an illness. The wheat makes the healing ineffective, but bloodletting to lighten the body still lightens it. -/
namespace Talmud.WheatBeforeBloodletting
open Catalog

def paragraph6 : List String := ["אמר", "שמואל", "ד'", "דהוא", "ד'", "ד'", "דהוא", "ארביסר", "ד'", "דהוא", "עשרים", "וארבעה", "ד'", "דליכא", "ארבע", "בתריה", "סכנתא"]
def paragraph7 : List String := ["ר\"ח", "ושני", "לו", "חולשא", "שלישי", "לו", "סכנה", "מעלי", "יומא", "טבא", "חולשא", "מעלי", "יומא", "דעצרתא", "סכנתא", "וגזרו", "רבנן", "אכולהו", "מעלי", "יומא", "טבא", "משום", "יומא", "טבא", "דעצרת", "דנפיק", "ביה", "זיקא", "ושמיה", "טבוח", "דאי", "לא", "קבלו", "ישראל", "תורה", "הוה", "טבח", "להו", "לבשרייהו", "ולדמייהו"]
def paragraph8 : List String := ["אמר", "שמואל", "אכל", "חטה", "והקיז", "דם", "לא", "הקיז", "אלא", "לאותה", "חטה", "והנ\"מ", "לרפואה", "אבל", "לאוקולי", "מיקיל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev listedDay (tens : Nat) : Nat := 10 * tens + 4
abbrev lettingEffective (ateWheat forHealing : Bool) := !(ateWheat && forHealing)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 10 = ["ד'", "דהוא", "ד'", "ד'", "דהוא", "ארביסר", "ד'", "דהוא", "עשרים", "וארבעה"]) ∧
    (t ≤ 2 → listedDay t % 10 = 4 ∧ listedDay 0 = 4 ∧ listedDay 1 = 14 ∧ listedDay 2 = 24) := by
  refine ⟨by decide, ?_⟩
  unfold listedDay
  omega

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 59).take 9 = ["אכל", "חטה", "והקיז", "דם", "לא", "הקיז", "אלא", "לאותה", "חטה"]) ∧
    (lettingEffective true true = false ∧ lettingEffective true false = true ∧ lettingEffective false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WheatBeforeBloodletting

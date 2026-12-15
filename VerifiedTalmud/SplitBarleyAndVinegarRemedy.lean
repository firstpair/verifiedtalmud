import VerifiedTalmud.Catalog
/-! 40a:4–5. The first flag marks barley soaked in water, the second that the grains split. Only split grains are forbidden. The first flag marks grain that begins to expand, the second soaking it in vinegar, which contracts it. Shmuel rules that the halakha is not like Rabbi Yosei. -/
namespace Talmud.SplitBarleyAndVinegarRemedy
open Catalog

def paragraph4 : List String := ["ת\"ר", "אין", "לותתין", "שעורין", "בפסח", "ואם", "לתת", "נתבקעו", "אסורות", "לא", "נתבקעו", "מותרות"]
def paragraph5 : List String := ["ר'", "יוסי", "אומר", "שורן", "בחומץ", "וחומץ", "צומתן", "אמר", "שמואל", "אין", "הלכה", "כר'", "יוסי"]

def words : List String := paragraph4 ++ paragraph5
abbrev barleyForbidden (soaked split : Bool) : Bool := soaked && split
abbrev yoseiRemedy (expanding inVinegar : Bool) : Bool := expanding && inVinegar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 1 = ["יוסי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["נתבקעו", "אסורות", "לא", "נתבקעו", "מותרות"]) ∧
    (barleyForbidden true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 4 = ["שורן", "בחומץ", "וחומץ", "צומתן"]) ∧
    (yoseiRemedy true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SplitBarleyAndVinegarRemedy

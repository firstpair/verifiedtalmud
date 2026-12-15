import VerifiedTalmud.Catalog
/-! 11a:5–6. The verse is a blessing for later generations, so it says nothing about the season of creation. The first flag is that the verse is read as a blessing for the generations; the second that the world was created in Tishrei. Rabbi Yehoshua ben Levi says all the acts of creation were created at their full stature, so the trees bore fruit at creation in any season. The first flag is creation at full stature; the second that creation was in Nisan. -/
namespace Talmud.CreatedAtFullStature
open Catalog

def paragraph5 : List String := ["ואידך", "נמי", "הא", "כתיב", "עץ", "עושה", "פרי", "ההוא", "לברכה", "לדורות", "הוא", "דכתיב"]
def paragraph6 : List String := ["ואידך", "נמי", "הא", "כתיב", "עץ", "פרי", "ההוא", "כדר'", "יהושע", "בן", "לוי", "דא\"ר", "יהושע", "בן", "לוי", "כל", "מעשה", "בראשית", "(לקומתן)", "נבראו", "לדעתן", "נבראו", "לצביונן", "נבראו", "שנא'", "(בראשית", "ב,", "א)", "ויכלו", "השמים", "והארץ", "וכל", "צבאם", "אל", "תקרי", "צבאם", "אלא", "צביונם"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitsTishrei (blessingForGenerations : Bool) (tishreiView : Bool) : Bool := !tishreiView || blessingForGenerations
abbrev fruitAtCreation (fullStature nisanView : Bool) : Bool := fullStature || nisanView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 20).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 7).take 5 = ["ההוא", "לברכה", "לדורות", "הוא", "דכתיב"]) ∧
    (fitsTishrei true t = true ∧ fitsTishrei false true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 27).take 3 = ["כל", "מעשה", "בראשית"]) ∧
    (fruitAtCreation true n = true ∧ fruitAtCreation false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CreatedAtFullStature

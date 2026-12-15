import VerifiedTalmud.Catalog
/-! 16a:10–11. The first flag marks a woman who examined herself at the time of her period, the second the view that periods are by Torah law. Both hold periods are by Torah law; she is pure if she examined herself and impure if not. They disagree about the periods themselves: for the Sage who holds they are rabbinic there is no Torah impurity even without examination. -/
namespace Talmud.ExaminedAtTheExpectedPeriod
open Catalog

def paragraph10 : List String := ["אמר", "ר'", "זירא", "דכ\"ע", "וסתות", "דאורייתא", "כאן", "שבדקה", "עצמה", "כשיעור", "וסת", "כאן", "שלא", "בדקה", "עצמה", "כשיעור", "וסת"]
def paragraph11 : List String := ["ר\"נ", "בר", "יצחק", "אמר", "בוסתות", "גופייהו", "קמיפלגי", "דמ\"ס", "וסתות", "דאורייתא", "ומר", "סבר", "וסתות", "דרבנן"]

def words : List String := paragraph10 ++ paragraph11
abbrev impure (examined torahPeriods : Bool) : Bool := torahPeriods && !examined

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "זירא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 17).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 6).take 5 = ["כאן", "שבדקה", "עצמה", "כשיעור", "וסת"]) ∧
    (impure true t = false ∧ impure false true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 21).take 3 = ["בוסתות", "גופייהו", "קמיפלגי"]) ∧
    (impure e false = false ∧ impure false true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExaminedAtTheExpectedPeriod

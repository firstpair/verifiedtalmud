import VerifiedTalmud.Catalog
/-! 7b:10–11. The baraita reads “and he shall dip”: dip, not sop up. The first flag is that the priest dipped; the second that the blood held enough for dipping from the outset. Rabbi Elazar, quoted by the Amora Rabbi Zerika, is taken to be Rabbi Elazar ben Pedat. There must be enough blood for dipping from the start; then dipping is valid. -/
namespace Talmud.DippingNotSoppingInTheBlood
open Catalog

def paragraph10 : List String := ["ואיתמר", "א\"ר", "זריקא", "אמר", "רבי", "אלעזר", "אף", "בדם", "לא", "קידש", "אמר", "רבא", "תניא", "נמי", "הכי", "(בפני", "כהן", "מניח)", "וטבל", "ולא", "מספיג"]
def paragraph11 : List String := ["בדם", "שיהא", "בדם", "שיעור", "טבילה", "מעיקרו", "מן", "הדם", "מן", "הדם", "שבענין"]

def words : List String := paragraph10 ++ paragraph11
abbrev validDipping (dipped enoughFromStart : Bool) := dipped && enoughFromStart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 2).take 1 = ["זריקא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 2 = ["רבי", "אלעזר"]) else
  if p = «rava» then decide ((words.drop 10).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 3 = ["וטבל", "ולא", "מספיג"]) ∧
    (validDipping false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["שיהא", "בדם", "שיעור", "טבילה", "מעיקרו"]) ∧
    (validDipping d false = false ∧ validDipping true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DippingNotSoppingInTheBlood

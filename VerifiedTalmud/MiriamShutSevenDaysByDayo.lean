import VerifiedTalmud.Catalog
/-! 25a:6–8. A father’s rebuke would bring seven days of shame, so the Shekhina’s would bring fourteen; the principle of dayo (it is sufficient) limits it to the source’s seven. The Rabbis hold that the seven days of the Shekhina are written. Rabbi Tarfon, cited by the abbreviation ר"ט, is left unnamed. “And Miriam was shut up” teaches that dayo applies in general, not only for Moses’ honour: applied to the base of seven days, it gives seven rather than fourteen. -/
namespace Talmud.MiriamShutSevenDaysByDayo
open Catalog

def paragraph6 : List String := ["ורבנן", "שבעה", "דשכינה", "כתיבי", "תסגר", "שבעת", "ימים"]
def paragraph7 : List String := ["ור\"ט", "ההוא", "תסגר", "דדרשינן", "דיו", "הוא"]
def paragraph8 : List String := ["ורבנן", "כתיב", "קרא", "אחרינא", "ותסגר", "מרים", "ור\"ט", "ההוא", "דאפי'", "בעלמא", "דרשינן", "דיו", "ולא", "תאמר", "הכא", "משום", "כבודו", "של", "משה", "אבל", "בעלמא", "לא", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev shutDays (dayo : Bool) (base : Nat) : Nat := if dayo then base else 2 * base

def inPassage (p : Person) : Bool :=
  if p = «miriam» then decide ((words.drop 17).take 2 = ["ותסגר", "מרים"]) else
  if p = «moses» then decide ((words.drop 29).take 3 = ["כבודו", "של", "משה"]) else
  false

theorem textualCase  :
    (inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     (words.drop 4).take 3 = ["תסגר", "שבעת", "ימים"]) ∧
    (shutDays true 7 = 7 ∧ shutDays false 7 = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     (words.drop 17).take 2 = ["ותסגר", "מרים"]) ∧
    (shutDays true 7 + 7 = shutDays false 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiriamShutSevenDaysByDayo

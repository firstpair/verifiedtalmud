import VerifiedTalmud.Catalog
/-! 81b:11. First flag: both possible punishments are corporal (death and lashes); second: the view of Rabbi Shimon ben Lakish. The Gemara supposes that he exempts only where both punishments are corporal. The same flags. Had the dispute been stated only for the case of death and lashes, one might say that where the other penalty is monetary he agrees with Rabbi Yoḥanan that the payment is owed; so both cases are needed. -/
namespace Talmud.BothCasesOfTheUnwarnedSlaughter
open Catalog

def words : List String := ["וצריכא", "דאי", "אשמועינן", "בהא", "בהא", "קאמר", "רבי", "שמעון", "בן", "לקיש", "אבל", "בהא", "אימא", "מודי", "ליה", "לרבי", "יוחנן"]

abbrev exemptUnwarned (bothCorporal lakishView : Bool) : Bool := lakishView && bothCorporal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["בהא", "קאמר", "רבי", "שמעון", "בן", "לקיש"]) ∧
    (exemptUnwarned true true = true ∧ exemptUnwarned b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["אימא", "מודי", "ליה", "לרבי", "יוחנן"]) ∧
    (exemptUnwarned false b = false ∧ exemptUnwarned true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BothCasesOfTheUnwarnedSlaughter

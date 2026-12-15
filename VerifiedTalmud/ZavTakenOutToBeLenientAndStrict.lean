import VerifiedTalmud.Catalog
/-! 35a:14. A baraita (Rabbi Yitzḥak, a Tanna, left unnamed): the zav is singled out to be lenient, since an emission caused by an accident does not make him impure; flags: an accident caused it. He was included among those with a seminal emission, for whom even an accidental emission makes impure; only the zav was taken out to differ. -/
namespace Talmud.ZavTakenOutToBeLenientAndStrict
open Catalog

def words : List String := ["תא", "שמע", "רבי", "יצחק", "אומר", "והלא", "זב", "בכלל", "בעל", "קרי", "היה", "ולמה", "יצא", "להקל", "עליו", "ולהחמיר", "עליו", "להקל", "עליו", "שאין", "מטמא", "באונס", "ולהחמיר", "עליו"]

abbrev emissionImpure (zav accident : Bool) : Bool := !zav || !accident

theorem textualCase (a : Bool) :
    ((words.drop 17).take 5 = ["להקל", "עליו", "שאין", "מטמא", "באונס"]) ∧
    (emissionImpure true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 5).take 6 = ["והלא", "זב", "בכלל", "בעל", "קרי", "היה"]) ∧
    (emissionImpure false true = true ∧ emissionImpure true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavTakenOutToBeLenientAndStrict

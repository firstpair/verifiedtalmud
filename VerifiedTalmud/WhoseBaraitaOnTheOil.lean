import VerifiedTalmud.Catalog
/-! 51a:15–16. Two: one teaches that the verse adds oil, and Rabbi Yishmael responds with the derivation. The Rabbi Yishmael of Abaye’s answer is not linked. He assigns the whole baraita to one tanna, Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka. -/
namespace Talmud.WhoseBaraitaOnTheOil
open Catalog

def paragraph15 : List String := ["אמר", "אביי", "מאן", "תנא", "בשמן", "להוסיף", "ר\"ש", "היא", "(ואילו", "לא", "נאמר", "קאמר)", "ובדינא", "מאן", "קא", "מהדר", "רבי", "ישמעאל"]
def paragraph16 : List String := ["רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "כולה", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "היא"]

def words : List String := paragraph15 ++ paragraph16
def tannaim (p : Person) : Nat := if p = «abaye» then 2 else if p = «rav-huna-b-r-yehoshua» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אמר", "אביי", "מאן", "תנא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 18).take 6 = ["רב", "הונא", "בריה", "דרב", "יהושע", "אמר"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 26).take 7 = ["ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 12).take 6 = ["ובדינא", "מאן", "קא", "מהדר", "רבי", "ישמעאל"]) ∧
    (tannaim «abaye» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 24).take 10 = ["כולה", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "היא"]) ∧
    (tannaim «rav-huna-b-r-yehoshua» = 1 ∧ tannaim «rav-huna-b-r-yehoshua» < tannaim «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseBaraitaOnTheOil

import VerifiedTalmud.Catalog
/-! 30a:12–13. The first flag selects Rabbi Meir’s rule and the second records an established suspicion in one matter. Record the first version of the names. The paragraph adds a second version with Rabbi Yoḥanan as teacher, which is not modeled. -/
namespace Talmud.SuspectForOneMatter
open Catalog

def paragraph12 : List String := ["איכא", "דאמרי", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "זו", "דברי", "ר'", "עקיבא", "סתימתאה", "אבל", "חכמים", "אומרים", "חשוד", "על", "המעשר", "חשוד", "על", "השביעית", "ומאן", "חכמים", "רבי", "מאיר", "היא", "דאמר", "חשוד", "לדבר", "אחד", "הוי", "חשוד", "לכל", "התורה", "כולה"]
def paragraph13 : List String := ["רבי", "יונה", "ור'", "ירמיה", "תלמידי", "ר'", "זעירא", "ואמרי", "לה", "ר'", "יונה", "ור'", "זעירא", "תלמידי", "ר'", "יוחנן", "חד", "אמר", "אבל", "חכ\"א", "חשוד", "על", "השביעית"]

def words : List String := paragraph12 ++ paragraph13
abbrev suspected (meir one : Bool) := meir && one
abbrev teacher (p : Person) : Option Person := if p = «rabbi-yonah» then some «rav-zera» else if p = «rabbi-yirmeyah» then some «rav-zera» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 3).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 12).take 2 = ["ר'", "עקיבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 26).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yonah» then decide ((words.drop 38).take 2 = ["רבי", "יונה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 40).take 2 = ["ור'", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 43).take 2 = ["ר'", "זעירא"]) else
  false

theorem textualCase (m o : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 30).take 8 = ["חשוד", "לדבר", "אחד", "הוי", "חשוד", "לכל", "התורה", "כולה"]) ∧
    (suspected m o = true ↔ m = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 38).take 7 = ["רבי", "יונה", "ור'", "ירמיה", "תלמידי", "ר'", "זעירא"]) ∧
    (teacher «rabbi-yonah» = some «rav-zera» ∧ teacher «rabbi-yirmeyah» = some «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuspectForOneMatter

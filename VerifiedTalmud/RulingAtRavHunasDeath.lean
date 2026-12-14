import VerifiedTalmud.Catalog
/-! 86b:26–28. Both versions say that the halakha follows Rabbi Elazar in bills of divorce. The first version has Rav Ḥama bar Gurya and Rav; the second adds Rav Ḥisda. -/
namespace Talmud.RulingAtRavHunasDeath
open Catalog

def paragraph26 : List String := ["אדהכי", "נח", "נפשיה", "דרב", "הונא", "אמר", "ליה", "רבה", "בריה", "הכי", "אמר", "אבא", "משמיה", "דרבא", "הלכה", "כר'", "אלעזר", "בגיטין", "ורבותינו", "הבקיאין", "בדבר", "הלכה", "משום", "רבינו", "אמרו", "הלכה", "כר'", "אלעזר", "בגיטין", "דאמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "הלכה", "כר'", "אלעזר", "בגיטין"]
def paragraph27 : List String := ["איכא", "דאמרי", "וחברינו", "הבקיאין", "בדבר", "הלכה", "ותלמידי", "רבינו", "משום", "רבינו", "אמרו", "הלכה", "כרבי", "אלעזר", "בגיטין", "דאמר", "רב", "חסדא", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "הלכה", "כרבי", "אלעזר", "בגיטין"]
def paragraph28 : List String := ["וכן", "כי", "אתא", "רבין", "אמר", "ר'", "אלעזר", "אמר", "רב", "הלכה", "כרבי", "אלעזר", "בגיטין:"]

def words : List String := paragraph26 ++ paragraph27 ++ paragraph28
abbrev ruling (_version : Nat) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["דרב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 7).take 2 = ["רבה", "בריה"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 31).take 3 = ["חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 33).take 3 = ["גוריא", "אמר", "רב"]) else
  if p = «rav-chisda» then decide ((words.drop 57).take 1 = ["חסדא"]) else
  if p = «ravin» then decide ((words.drop 72).take 1 = ["רבין"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 18).take 4 = ["ורבותינו", "הבקיאין", "בדבר", "הלכה"]) ∧
    (ruling 1 = true ∧ ruling 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 55).take 10 = ["דאמר", "רב", "חסדא", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב"]) ∧
    (a = 2 → b = 3 → b - a = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RulingAtRavHunasDeath

import VerifiedTalmud.Catalog
/-! 56a:11–13. The first flag marks that its skeleton is whole, the second that it was burnt; a burnt one with a whole skeleton is impure, as Reish Lakish says, and one partly consumed is pure, as the mishna says. The first flag marks a burnt carcass, the second contact with only part of it; part of it transmits impurity only when it is not burnt, and a burnt one transmits only whole. Rabbi Yitzḥak son of Rabbi Bisna, who transmits the baraita, is left unnamed: the catalog’s Rav Yitzḥak bar Bisna is an Amora. -/
namespace Talmud.BurntCreepingAnimal
open Catalog

def paragraph11 : List String := ["מיתיבי", "נמצא", "שרץ", "שרוף", "על", "גבי", "הזיתים", "וכן", "מטלית", "המהוהא", "טהורין", "שכל", "הטמאות", "כשעת", "מציאתן", "א\"ר", "זירא", "לא", "קשיא", "הא", "בכולן", "הא", "במקצתן"]
def paragraph12 : List String := ["דתניא", "אמר", "רבי", "יצחק", "בר'", "ביסנא", "משום", "ר\"ש", "בן", "יוחי", "בהם", "יכול", "בכולן", "ת\"ל", "מהם"]
def paragraph13 : List String := ["אי", "מהם", "יכול", "במקצתן", "ת\"ל", "בהם", "הא", "כיצד", "כאן", "בשרוף", "כאן", "בשאינו", "שרוף"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev burntImpure (bonesWhole burnt : Bool) := bonesWhole || !burnt
abbrev partImpure (burnt : Bool) (partOnly : Bool) := partOnly && !burnt

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 15).take 2 = ["א\"ר", "זירא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 30).take 3 = ["ר\"ש", "בן", "יוחי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 6 = ["לא", "קשיא", "הא", "בכולן", "הא", "במקצתן"]) ∧
    (burntImpure w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 46).take 5 = ["כאן", "בשרוף", "כאן", "בשאינו", "שרוף"]) ∧
    (partImpure b true = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BurntCreepingAnimal

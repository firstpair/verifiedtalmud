import VerifiedTalmud.Catalog
/-! 56a:7–9. The first flag marks a moist carcass, the second an intact skeleton. Reish Lakish: a dried one with its skeleton intact still imparts impurity; Rabbi Zeira reconciles this with the mishna by distinguishing the whole from a part. A part imparts impurity when moist, and a dried one only when whole. The baraita is cited by Rabbi Yitzḥak son of Rabbi Bisna, left unnamed here. -/
namespace Talmud.DriedCreepingAnimalWithItsSkeleton
open Catalog

def paragraph7 : List String := ["והשרץ", "אמר", "ריש", "לקיש", "שרץ", "שיבש", "ושלדו", "קיימת", "טמא", "והאנן", "תנן", "מטמאין", "לחין", "ואין", "מטמאין", "יבשין", "אמר", "רבי", "זירא", "לא", "קשיא", "הא", "בכולן", "הא", "במקצתן"]
def paragraph8 : List String := ["דתניא", "א\"ר", "יצחק", "ברבי", "ביסנא", "אמר", "רבי", "שמעון", "בן", "יוחי", "(ויקרא", "י״א:כ״ו)", "בהם", "יכול", "בכולן", "ת\"ל", "מהם"]
def paragraph9 : List String := ["אי", "מהם", "יכול", "במקצתן", "תלמוד", "לומר", "בהם", "הא", "כיצד", "כאן", "בלח", "כאן", "ביבש"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev impure (moist wholeSkeleton : Bool) := moist || wholeSkeleton

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 4 = ["אמר", "ריש", "לקיש", "שרץ"]) else
  if p = «rav-zera» then decide ((words.drop 16).take 4 = ["אמר", "רבי", "זירא", "לא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 30).take 5 = ["אמר", "רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 5 = ["שרץ", "שיבש", "ושלדו", "קיימת", "טמא"]) ∧
    (impure false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 51).take 4 = ["כאן", "בלח", "כאן", "ביבש"]) ∧
    (impure true false = true ∧ impure false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DriedCreepingAnimalWithItsSkeleton

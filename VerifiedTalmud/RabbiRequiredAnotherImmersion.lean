import VerifiedTalmud.Catalog
/-! 25a:18–20. The flags mark a place fit for water to reach and an obstruction. Rabbi (Rabbi Yehuda HaNasi), as Ravin reports, required another immersion. Rav Adda and Rabbi Yitzḥak in the chain are left unnamed: the plain names do not settle which. The flags mark flour suitable for mingling and actual mingling. What is suitable need not be mingled; what is unsuitable must be. So the mouth must be fit for water, though water need not enter. -/
namespace Talmud.RabbiRequiredAnotherImmersion
open Catalog

def paragraph18 : List String := ["וסבר", "רבי", "לענין", "טבילה", "כטמון", "דמי", "והאמר", "רבין", "אמר", "רב", "אדא", "אמר", "רבי", "יצחק", "מעשה", "בשפחה", "של", "בית", "רבי", "שטבלה", "ועלתה", "ונמצא", "עצם", "בין", "שיניה", "והצריכה", "רבי", "טבילה", "אחרת"]
def paragraph19 : List String := ["נהי", "דביאת", "מים", "לא", "בעינן", "מקום", "הראוי", "לבוא", "בו", "מים", "בעינן"]
def paragraph20 : List String := ["כדרבי", "זירא", "דאמר", "רבי", "זירא", "כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו", "ושאינו", "ראוי", "לבילה", "בילה", "מעכבת", "בו"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev immersionValid (fitForWater blocked : Bool) : Bool := fitForWater && !blocked
abbrev validOffering (suitable mingled : Bool) : Bool := suitable || mingled

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 7).take 1 = ["רבין"]) else
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  if p = «rav-zera» then decide ((words.drop 41).take 1 = ["זירא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 4 = ["והצריכה", "רבי", "טבילה", "אחרת"]) ∧
    (immersionValid f true = false ∧ immersionValid true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 45).take 7 = ["כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו"]) ∧
    (validOffering true m = true ∧ validOffering false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbiRequiredAnotherImmersion

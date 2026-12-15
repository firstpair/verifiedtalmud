import VerifiedTalmud.Catalog
/-! 10b:28. Rabbi Abba bar Kahana reads Ecclesiastes 2:26 of the Megillah: the sinner who gathers is Haman, and what he gathered is given to the good man, Mordecai, as Esther set Mordecai over Haman’s house. The first flag says the man is good before God, the second that he is the one set to gather; wisdom and joy go to the good man, Mordecai, and gathering to the sinner, Haman. -/
namespace Talmud.WisdomToMordecaiGatheringToHaman
open Catalog

def words : List String := ["רבי", "אבא", "בר", "כהנא", "פתח", "לה", "פיתחא", "להאי", "פרשתא", "מהכא", "(קהלת", "ב,", "כו)", "לאדם", "שטוב", "לפניו", "נתן", "חכמה", "ודעת", "ושמחה", "זה", "מרדכי", "הצדיק", "ולחוטא", "נתן", "ענין", "לאסוף", "ולכנוס", "זה", "המן", "לתת", "לטוב", "לפני", "האלהים", "זה", "מרדכי", "ואסתר", "דכתיב", "ותשם", "אסתר", "את", "מרדכי", "על", "בית", "המן"]

abbrev receives (p : Person) : Person := if p = «haman» then «mordekhai» else p
abbrev given (good : Bool) (gatherer : Bool) : Bool := good && !gatherer

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 0).take 4 = ["רבי", "אבא", "בר", "כהנא"]) else
  if p = «mordekhai» then decide ((words.drop 21).take 1 = ["מרדכי"]) else
  if p = «haman» then decide ((words.drop 29).take 1 = ["המן"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 30).take 7 = ["לתת", "לטוב", "לפני", "האלהים", "זה", "מרדכי", "ואסתר"]) ∧
    (receives «haman» = «mordekhai» ∧ receives «mordekhai» = «mordekhai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 13).take 10 = ["לאדם", "שטוב", "לפניו", "נתן", "חכמה", "ודעת", "ושמחה", "זה", "מרדכי", "הצדיק"]) ∧
    (given a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WisdomToMordecaiGatheringToHaman

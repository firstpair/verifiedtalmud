import VerifiedTalmud.Catalog
/-! 71b:7–8. Fiber 0 is flax, fiber 1 wool; the flag marks fibers that have been beaten. Rabbi Yosei son of Rabbi Ḥanina reads bad as something growing stalk by stalk; the Gemara objects that wool also splits by itself. The fibers are as above. Flax also splits, but only when beaten. Ravina instead proves it from “linen [pishtim] mitres” in Ezekiel. Plain Ravina is taken as ravina-(i). -/
namespace Talmud.LinenSplitsWhenBeaten
open Catalog

def paragraph7 : List String := ["מאי", "משמע", "דהאי", "שש", "כיתנא", "הוא", "אמר", "רבי", "יוסי", "ברבי", "חנינא", "דאמר", "קרא", "בד", "דבר", "העולה", "מן", "הקרקע", "בד", "בד", "ואימא", "עמרא", "עמרא", "איפצולי", "מיפצלא", "כיתנא", "נמי", "איפצולי", "מפציל", "כיתנא", "אגב", "לקותיה", "מפציל"]
def paragraph8 : List String := ["רבינא", "אמר", "מהכא", "(יחזקאל", "מד,", "יח)", "פארי", "פשתים", "יהיו", "על", "ראשם", "ומכנסי", "פשתים", "יהיו", "על", "מתניהם"]

def words : List String := paragraph7 ++ paragraph8
abbrev splitsStalkByStalk (fiber : Nat) (beaten : Bool) : Bool := decide (fiber = 1) || beaten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 6).take 5 = ["אמר", "רבי", "יוסי", "ברבי", "חנינא"]) else
  if p = «ravina-(i)» then decide ((words.drop 33).take 3 = ["רבינא", "אמר", "מהכא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 20).take 5 = ["ואימא", "עמרא", "עמרא", "איפצולי", "מיפצלא"]) ∧
    (splitsStalkByStalk 1 false = true ∧ splitsStalkByStalk 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 29).take 4 = ["כיתנא", "אגב", "לקותיה", "מפציל"]) ∧
    (splitsStalkByStalk 0 b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LinenSplitsWhenBeaten

import VerifiedTalmud.Catalog
/-! 56a:6–7. The first flag marks animals bought as fetuses, the second animals bought after birth. Rabbi Asi says in the name of Rabbi Yoḥanan that the fetuses all enter the pen. “You shall do” excludes only an animal already “done”, i.e. born, when bought; whatever else holds, one bought after birth does not enter. -/
namespace Talmud.PurchasedFetusesEnterThePen
open Catalog

def paragraph6 : List String := ["אי", "מה", "בנך", "אינו", "בלקוח", "כלל", "אף", "שורך", "וצאנך", "אינו", "בלקוח", "כלל", "אלמה", "א\"ר", "אסי", "א\"ר", "יוחנן", "לקח", "עשרה", "עוברין", "במעי", "אמן", "כולם", "נכנסין", "לדיר", "להתעשר"]
def paragraph7 : List String := ["אמר", "רבא", "אמר", "קרא", "תעשה", "בשעת", "עשייה", "מיעט", "הכתוב"]

def words : List String := paragraph6 ++ paragraph7
abbrev entersPen (boughtAsFetus boughtAfterBirth : Bool) : Bool := !boughtAfterBirth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 14).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «rava» then decide ((words.drop 27).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 9 = ["לקח", "עשרה", "עוברין", "במעי", "אמן", "כולם", "נכנסין", "לדיר", "להתעשר"]) ∧
    (entersPen f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 5 = ["תעשה", "בשעת", "עשייה", "מיעט", "הכתוב"]) ∧
    (entersPen f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PurchasedFetusesEnterThePen

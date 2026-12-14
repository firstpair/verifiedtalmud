import VerifiedTalmud.Catalog
/-! 30a:7–8. The partner who takes ten lambs takes them in exchange for the dog, so those ten are “the price of a dog” and forbidden; the nine taken with the dog are permitted. The function counts the lambs taken against the dog. “Both of them” means two and not four: of the four combinations of payment or price with prostitute or dog, only the payment to a prostitute and the price of a dog are barred. The flags mark a payment (rather than a price) and a prostitute (rather than a dog). -/
namespace Talmud.NineteenLambsAndADog
open Catalog

def paragraph7 : List String := ["וכן", "שני", "שותפין", "שחלקו", "אחד", "נטל", "עשרה", "ואחד", "תשעה", "וכלב", "שכנגד", "הכלב", "אסור", "ושעם", "הכלב", "מותר"]
def paragraph8 : List String := ["אתנן", "הכלב", "ומחיר", "זונה", "הרי", "אלו", "מותרין", "שנאמ'", "שנים", "ולא", "ארבעה", "ולדותיהן", "מותרין", "הן", "ולא", "ולדותיהן"]

def words : List String := paragraph7 ++ paragraph8
abbrev againstDog (lambs withDog : Nat) : Nat := lambs - withDog
abbrev barred (payment toProstitute : Bool) : Bool := (payment && toProstitute) || (!payment && !toProstitute)

theorem textualCase (n k : Nat) :
    ((words.drop 4).take 6 = ["אחד", "נטל", "עשרה", "ואחד", "תשעה", "וכלב"]) ∧
    (againstDog 19 9 = 10 ∧ (k ≤ n → againstDog n k + k = n)) := by
  refine ⟨by decide, ?_⟩
  unfold againstDog
  omega

theorem consequence  :
    ((words.drop 24).take 3 = ["שנים", "ולא", "ארבעה"]) ∧
    (([(true,true),(true,false),(false,true),(false,false)].filter (fun x => barred x.1 x.2)).length = 2 ∧ barred true false = false ∧ barred false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineteenLambsAndADog

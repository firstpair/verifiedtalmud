import VerifiedTalmud.Catalog
/-! 82a:3–5. The flag marks second-tithe money. Rabbi Ami says it does not, because the sanctity of a peace offering is not strong enough to take hold of second-tithe sanctity. A wild animal cannot be a peace offering, so Rabba says the buyer is like one who bought an ox for ploughing; following Rav, the hide does not become non-sacred. -/
namespace Talmud.SecondTitheMoneyDesignatedForPeaceOfferings
open Catalog

def paragraph3 : List String := ["אמר", "ר'", "אמי", "המתפיס", "מעות", "מעשר", "שני", "לשלמים", "לא", "קנו", "שלמים", "מאי", "טעמא", "דלא", "אלימא", "קדושת", "השלמים", "למיחל", "אקדושת", "מעשר", "שני"]
def paragraph4 : List String := ["מיתיבי", "הלוקח", "חיה", "לזבחי", "שלמים", "ובהמה", "לבשר", "תאוה", "לא", "יצא", "העור", "לחולין", "לאו", "למימרא", "דקני", "שלמים"]
def paragraph5 : List String := ["הא", "איתמר", "עלה", "אמר", "רב", "לא", "קני", "שלמים", "ומאי", "לא", "יצא", "העור", "לחולין", "הכי", "קאמר", "אינו", "בתורת", "לצאת", "העור", "לחולין", "מאי", "טעמא", "אמר", "רבה", "נעשה", "כלוקח", "שור", "לחרישה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev becomesPeaceOffering (secondTitheMoney : Bool) : Bool := !secondTitheMoney
abbrev hideLeavesTithe (wildAnimal forPeaceOffering : Bool) : Bool := !(wildAnimal && forPeaceOffering)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 3 = ["אמי", "המתפיס", "מעות"]) else
  if p = «rav» then decide ((words.drop 40).take 3 = ["אמר", "רב", "לא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 59).take 3 = ["אמר", "רבה", "נעשה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 8 = ["המתפיס", "מעות", "מעשר", "שני", "לשלמים", "לא", "קנו", "שלמים"]) ∧
    (becomesPeaceOffering m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 61).take 4 = ["נעשה", "כלוקח", "שור", "לחרישה"]) ∧
    (hideLeavesTithe true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondTitheMoneyDesignatedForPeaceOfferings

import VerifiedTalmud.Catalog
/-! 33a:8–10. The mishna lists three: contributing his half-shekel, repaying his debt, and returning his lost item. The Gemara then asks which tanna holds this, and Rav Hoshaya answers. The first flag marks an act that only keeps away a loss, the second one that gives direct benefit. Paying his debt merely chases away a lion and is permitted. -/
namespace Talmud.PayingTheShekelOfOneBarredByVow
open Catalog

def paragraph8 : List String := ["מתני׳", "המודר", "הנאה", "מחבירו", "שוקל", "לו", "את", "שקלו", "ופורע", "את", "חובו", "ומחזיר", "לו", "את", "אבידתו", "מקום", "שנוטלין", "עליה", "שכר", "תיפול", "הנאה", "להקדש"]
def paragraph9 : List String := ["גמ׳", "אלמא", "אברוחי", "ארי", "בעלמא", "הוא", "ושרי"]
def paragraph10 : List String := ["מאן", "תנא", "אמר", "רב", "הושעיא", "זו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev permittedServices : List String := ["half-shekel", "debt", "lost item"]
abbrev mayPay (preventsLoss givesBenefit : Bool) : Bool := preventsLoss && !givesBenefit

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 31).take 3 = ["אמר", "רב", "הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 4).take 11 = ["שוקל", "לו", "את", "שקלו", "ופורע", "את", "חובו", "ומחזיר", "לו", "את", "אבידתו"]) ∧
    (permittedServices.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 23).take 6 = ["אלמא", "אברוחי", "ארי", "בעלמא", "הוא", "ושרי"]) ∧
    (mayPay p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PayingTheShekelOfOneBarredByVow

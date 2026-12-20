import VerifiedTalmud.Catalog
/-! 33b:14. Rami bar Ḥama’s objection distinguishes even Rabbi Meir’s predictable produce example. For the additional payment the property must be stolen, the thief found and an exempting admission absent. Each stage can fail. Read the transition with the next line. Rava models a present conditional transfer of the cow. Once stolen and paid for by the keeper, the transfer condition can hold before the thief is identified. -/
namespace Talmud.AContingentRightToTheDoublePayment
open Catalog

def words : List String := ["אבל", "הכא"]
def context33bp13 : List String := ["מתקיף", "לה", "רמי", "בר", "חמא", "והא", "אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "ואפילו", "לר\"מ", "דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "ה\"מ", "כגון", "פירות", "דקל", "דעבידי", "דאתו"]
def context34ap1 : List String := ["מי", "יימר", "דמגנבא", "ואם", "תימצי", "לומר", "דמגנבא", "מי", "יימר", "דמשתכח", "גנב", "ואי", "משתכח", "גנב", "מי", "יימר", "דמשלם", "דלמא", "מודי", "ומפטר", "אמר", "רבא", "נעשה", "כאומר", "לו", "לכשתגנב", "ותרצה", "ותשלמני", "הרי", "פרתי", "קנויה", "לך", "מעכשיו"]


def futurePayment (stolen found confesses : Bool) := stolen && found && !confesses
def conditionalTransfer (stolen pays : Bool) := stolen && pays

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context33bp13.drop 0).take 5 = ["מתקיף", "לה", "רמי", "בר", "חמא"]) else
  if p = «rabbi-meir» then decide ((context33bp13.drop 13).take 2 = ["ואפילו", "לר\"מ"]) else
  if p = «rava» then decide ((context34ap1.drop 20).take 2 = ["אמר", "רבא"]) else
  false

theorem obstacles (theft caught admission : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context34ap1.drop 0).take 3 = ["מי", "יימר", "דמגנבא"] ∧
     (context34ap1.drop 17).take 3 = ["דלמא", "מודי", "ומפטר"] ∧
     (words.drop 0).take 2 = ["אבל", "הכא"]) ∧
    (futurePayment theft caught admission = false ↔ theft = false ∨ caught = false ∨ admission = true) := by
  refine ⟨by decide, ?_⟩
  cases theft <;> cases caught <;> cases admission <;> decide

theorem answer (theft paid admission : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (context34ap1.drop 0).take 3 = ["מי", "יימר", "דמגנבא"] ∧
     (words.drop 0).take 2 = ["אבל", "הכא"]) ∧
    (conditionalTransfer theft paid = true ∧ futurePayment theft false admission = false ↔ theft = true ∧ paid = true) := by
  refine ⟨by decide, ?_⟩
  cases theft <;> cases paid <;> cases admission <;> decide

end Talmud.AContingentRightToTheDoublePayment

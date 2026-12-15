import VerifiedTalmud.Catalog
/-! 55a:8. Each concerns declining an assigned honor. Model the action and the assignment separately. Rabbi Hama bar Hanina attributes the order to Joseph’s conduct. Formalize only the temporal comparison within this explanation. -/
namespace Talmud.JosephAndTheThirdItemInTheList
open Catalog

def words : List String := ["ס\"ת", "לקרות", "ואינו", "קורא", "דכתיב", "(דברים", "ל,", "כ)", "כי", "הוא", "חייך", "ואורך", "ימיך", "כוס", "של", "ברכה", "לברך", "ואינו", "מברך", "דכתיב", "(בראשית", "יב,", "ג)", "ואברכה", "מברכיך", "והמנהיג", "עצמו", "ברבנות", "דא\"ר", "חמא", "בר", "חנינא", "מפני", "מה", "מת", "יוסף", "קודם", "לאחיו", "מפני", "שהנהיג", "עצמו", "ברבנות:"]

abbrev refusal55 (asked didIt : Bool) := asked && !didIt
abbrev beforeBrothers55 (j earliest : Nat) := j < earliest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 29).take 3 = ["חמא", "בר", "חנינא"]) else
  if p = «joseph» then decide ((words.drop 35).take 1 = ["יוסף"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 0).take 4 = ["ס\"ת", "לקרות", "ואינו", "קורא"] ∧
     (words.drop 13).take 6 = ["כוס", "של", "ברכה", "לברך", "ואינו", "מברך"]) ∧
    (refusal55 a d = true ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (j e b : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 32).take 10 = ["מפני", "מה", "מת", "יוסף", "קודם", "לאחיו", "מפני", "שהנהיג", "עצמו", "ברבנות:"]) ∧
    (beforeBrothers55 j e → e ≤ b → beforeBrothers55 j b) := by
  refine ⟨by decide, ?_⟩
  unfold beforeBrothers55
  omega

end Talmud.JosephAndTheThirdItemInTheList

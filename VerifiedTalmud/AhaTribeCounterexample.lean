import VerifiedTalmud.Catalog
/-! 5b:14–15. Model eligibility by a positive minimum number of tribes. An assembly of two is compatible with a minimum that excludes a lone tribe. Rav Aḥa reads the promise as one further assembly represented by Benjamin alone. Restrict the inference to positive witness sizes. -/
namespace Talmud.AhaTribeCounterexample
open Catalog

def paragraph14 : List String := ["ורבי", "יהודה", "ורבי", "שמעון", "שבט", "אחד", "דאקרי", "קהל", "מנא", "להו", "אמרי", "דכתיב", "ויעמד", "יהושפט", "בקהל", "יהודה", "וירושלים", "(נכח", "חצר", "בית", "ה')", "[בבית", "ה'", "לפני", "החצר]", "החדשה", "מאי", "חדשה", "א\"ר", "יוחנן", "שחידשו", "דברים", "ואמרו", "טבול", "יום", "אל", "יכנס", "במחנה", "לויה"]
def paragraph15 : List String := ["מתקיף", "לה", "רב", "אחא", "בר", "יעקב", "ממאי", "דלמא", "שאני", "ירושלים", "דהוה", "נמי", "בנימין", "אלא", "אמר", "רב", "אחא", "בר", "יעקב", "דכתיב", "ויאמר", "אלי", "הנני", "מפרך", "והרביתיך", "ונתתיך", "לקהל", "עמים", "וגו'", "מאן", "אתיליד", "ליה", "ההיא", "שעתא", "בנימין", "ש\"מ", "ה\"ק", "רחמנא", "מתיליד", "לך", "השתא", "קהל", "אחרינא"]

def words : List String := paragraph14 ++ paragraph15
def entailsOne (count : Nat) := ∀ minimum : Nat, 1 ≤ minimum → minimum ≤ count → minimum ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["שמעון"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 1 = ["יוחנן"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 42).take 1 = ["אחא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 4).take 4 = ["שבט", "אחד", "דאקרי", "קהל"] ∧
     (words.drop 46).take 6 = ["דלמא", "שאני", "ירושלים", "דהוה", "נמי", "בנימין"]) ∧
    (¬ entailsOne 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  have := h 2 (by decide) (by decide)
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 68).take 6 = ["מאן", "אתיליד", "ליה", "ההיא", "שעתא", "בנימין"] ∧
     (words.drop 77).take 5 = ["מתיליד", "לך", "השתא", "קהל", "אחרינא"]) ∧
    (0 < n → (entailsOne n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  intro hn
  constructor
  · intro h
    have := h n hn (by omega)
    omega
  · intro he m _ hm
    omega

end Talmud.AhaTribeCounterexample

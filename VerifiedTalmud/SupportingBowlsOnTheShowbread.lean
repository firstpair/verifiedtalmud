import VerifiedTalmud.Catalog
/-! 94b:1–2. True selects Yohanan’s boat and false Hanina’s open box. Track support for the bowls in this comparison. Assume the special place is provided where necessary. -/
namespace Talmud.SupportingBowlsOnTheShowbread
open Catalog

def paragraph1 : List String := ["רבי", "חנינא", "אמר", "כמין", "תיבה", "פרוצה", "ר'", "יוחנן", "אמר", "כמין", "ספינה", "רוקדת"]
def paragraph2 : List String := ["בשלמא", "למאן", "דאמר", "כמין", "תיבה", "פרוצה", "היינו", "דהוו", "יתבי", "בזיכין", "אלא", "למאן", "דאמר", "כמין", "ספינה", "רוקדת", "היכי", "הוו", "יתבי", "בזיכין", "מקום", "עביד", "להו"]

def words : List String := paragraph1 ++ paragraph2
abbrev supports (boat recess : Bool) := !boat || recess

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 2 = ["רבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 12 = ["רבי", "חנינא", "אמר", "כמין", "תיבה", "פרוצה", "ר'", "יוחנן", "אמר", "כמין", "ספינה", "רוקדת"] ∧
     (words.drop 28).take 4 = ["היכי", "הוו", "יתבי", "בזיכין"]) ∧
    (supports b false = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 10 = ["כמין", "ספינה", "רוקדת", "היכי", "הוו", "יתבי", "בזיכין", "מקום", "עביד", "להו"]) ∧
    (supports b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SupportingBowlsOnTheShowbread

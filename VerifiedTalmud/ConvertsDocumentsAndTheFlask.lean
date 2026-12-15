import VerifiedTalmud.Catalog
/-! 49b:8–9. The first flag marks that he acquired the convert’s land, the second Rav Yeiva’s answer that he also means the document itself. One who seizes a convert’s document means the land; if he did not take the land he does not acquire the document either. מר״נ here is Rav Naḥman, as the English reads. The flags are as above. Rav Naḥman asks whether he needs the paper to cover his flask; Rav Yeiva answers that he does, so he acquires the document in any case. -/
namespace Talmud.ConvertsDocumentsAndTheFlask
open Catalog

def paragraph8 : List String := ["בעי", "מיניה", "רב", "ייבא", "סבא", "מר\"נ", "המחזיק", "בשטרותיו", "של", "גר", "מהו", "מאן", "דמחזיק", "בשטרא", "אדעתיה", "דארעא", "הוא", "דמחזיק", "ובארעא", "הא", "לא", "אחזיק", "ושטרא", "נמי", "לא", "קנה", "דלאו", "דעתיה", "אשטרא", "או", "דלמא", "דעתיה", "נמי", "אשטרא"]
def paragraph9 : List String := ["א\"ל", "עני", "מורי", "וכי", "לצור", "ע\"פ", "צלוחיתו", "הוא", "צריך", "א\"ל", "לצור", "ולצור"]

def words : List String := paragraph8 ++ paragraph9
abbrev acquiresDocument (gotLand followsYeiva : Bool) : Bool := gotLand || followsYeiva

def inPassage (p : Person) : Bool :=
  if p = «rav-yeiva-the-elder» then decide ((words.drop 2).take 3 = ["רב", "ייבא", "סבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 1 = ["מר\"נ"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-yeiva-the-elder» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 8 = ["ובארעא", "הא", "לא", "אחזיק", "ושטרא", "נמי", "לא", "קנה"]) ∧
    (acquiresDocument g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-yeiva-the-elder» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 2 = ["וכי", "לצור"]) ∧
    (acquiresDocument g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ConvertsDocumentsAndTheFlask

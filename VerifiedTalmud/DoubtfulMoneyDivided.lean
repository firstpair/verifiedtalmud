import VerifiedTalmud.Catalog
/-! 3a:1–3. Split the sum into two equal halves. The flag marks a rabbinic enactment. -/
namespace Talmud.DoubtfulMoneyDivided
open Catalog

def paragraph1 : List String := ["ואיכא", "למימר", "כולה", "למר", "ואיכא", "למימר", "כולה", "למר", "אמר", "סומכוס", "ממון", "המוטל", "בספק", "חולקין", "בלא", "שבועה", "הכא", "דליכא", "דררא", "דממונא", "דאיכא", "למימר", "דתרוייהו", "היא", "לא", "כ\"ש"]
def paragraph2 : List String := ["אפילו", "תימא", "סומכוס", "שבועה", "זו", "מדרבנן", "היא", "כדרבי", "יוחנן", "דאמר", "ר'", "יוחנן", "שבועה", "זו", "תקנת", "חכמים", "היא", "שלא", "יהא", "כל", "אחד", "ואחד", "הולך", "ותוקף", "בטליתו", "של", "חבירו", "ואומר", "שלי", "הוא"]
def paragraph3 : List String := ["לימא", "מתניתין", "דלא", "כרבי", "יוסי", "דאי", "כרבי", "יוסי", "הא", "אמר", "א\"כ", "מה", "הפסיד", "רמאי", "אלא", "הכל", "יהא", "מונח", "עד", "שיבא", "אליהו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev oathBiblical (enactment : Bool) := !enactment

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 8).take 2 = ["אמר", "סומכוס"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 2 = ["כדרבי", "יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 59).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase (total half : Nat) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 6 = ["ממון", "המוטל", "בספק", "חולקין", "בלא", "שבועה"]) ∧
    (total = half + half → total - half = half) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 38).take 5 = ["שבועה", "זו", "תקנת", "חכמים", "היא"]) ∧
    (oathBiblical e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DoubtfulMoneyDivided

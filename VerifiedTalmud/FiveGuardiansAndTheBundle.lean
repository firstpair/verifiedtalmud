import VerifiedTalmud.Catalog
/-! 10a:18–20. The first flag says the negligent guardian was needed to keep the ox safe, the second that he was negligent. A needed guardian who neglects his duty is liable; one who was not negligent is not. Rav Sheshet’s parallel objection about adding a bundle to a fire is named but not modeled. If the ox needed him he caused all the damage, which is obvious; if the ox was guarded without him, he did nothing. The first flag is false in the second branch, so he is not liable at all. -/
namespace Talmud.FiveGuardiansAndTheBundle
open Catalog

def paragraph18 : List String := ["מתקיף", "לה", "רבי", "זירא", "ותו", "ליכא", "והא", "איכא", "מסר", "שורו", "לחמשה", "בני", "אדם", "ופשע", "בו", "אחד", "מהן", "והזיק", "חייב"]
def paragraph19 : List String := ["היכי", "דמי", "אילימא", "דבלאו", "איהו", "לא", "הוה", "מינטר", "פשיטא", "דאיהו", "קעביד", "אלא", "דבלאו", "איהו", "נמי", "מינטר", "מאי", "קעביד"]
def paragraph20 : List String := ["מתקיף", "לה", "רב", "ששת", "והא", "איכא", "מרבה", "בחבילה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev liableGuard (needed negligent : Bool) : Bool := needed && negligent

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רבי", "זירא"]) else
  if p = «rav-sheshet» then decide ((words.drop 37).take 4 = ["מתקיף", "לה", "רב", "ששת"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 11 = ["מסר", "שורו", "לחמשה", "בני", "אדם", "ופשע", "בו", "אחד", "מהן", "והזיק", "חייב"]) ∧
    (liableGuard true true = true ∧ liableGuard n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 30).take 7 = ["אלא", "דבלאו", "איהו", "נמי", "מינטר", "מאי", "קעביד"]) ∧
    (liableGuard false g = false ∧ liableGuard true true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FiveGuardiansAndTheBundle

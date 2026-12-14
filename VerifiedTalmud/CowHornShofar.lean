import VerifiedTalmud.Catalog
/-! 26a:3–4. A true flag marks the horn of a cow. The Gemara answers that other horns bear both names while a cow’s horn bears only one. -/
namespace Talmud.CowHornShofar
open Catalog

def paragraph3 : List String := ["מתני׳", "כל", "השופרות", "כשרים", "חוץ", "משל", "פרה", "מפני", "שהוא", "קרן", "אמר", "רבי", "יוסי", "והלא", "כל", "השופרות", "נקראו", "קרן", "שנאמר", "(יהושע", "ו,", "ה)", "במשוך", "בקרן", "היובל:"]
def paragraph4 : List String := ["גמ׳", "שפיר", "קאמר", "רבי", "יוסי", "ורבנן", "כל", "השופרות", "אקרו", "שופר", "ואקרו", "קרן", "דפרה", "קרן", "אקרי", "שופר", "לא", "אקרי", "דכתיב", "(דברים", "לג,", "יז)", "בכור", "שורו", "הדר", "לו", "וקרני", "ראם", "קרניו"]

def words : List String := paragraph3 ++ paragraph4
abbrev fitFirst (cow : Bool) := !cow
abbrev fitYose (_cow : Bool) := true
abbrev calledShofar (cow : Bool) := !cow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 3 = ["אמר", "רבי", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 9 = ["כל", "השופרות", "כשרים", "חוץ", "משל", "פרה", "מפני", "שהוא", "קרן"]) ∧
    (fitFirst c ≠ fitYose c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 6 = ["דפרה", "קרן", "אקרי", "שופר", "לא", "אקרי"]) ∧
    (calledShofar c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CowHornShofar

import VerifiedTalmud.Catalog
/-! 8b:13–17. Among the four intentions named here the rejected similarity test excludes sin and guilt offerings. The reply instead treats “for a sacrifice” as an expansion. Rabbi Avin’s criterion on 9a:1 keeps an edible offering in an edible category. A burnt offering is a counterexample to unrestricted conversion. Of the two voluntary examples only peace offerings pass this additional screen. -/
namespace Talmud.DivertingThePaschalOffering
open Catalog

def paragraph13 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "שהוא", "שלא", "לשמו", "וכשר", "אף", "כל", "שהוא", "שלא", "לשמו", "וכשר"]
def paragraph14 : List String := ["אי", "מה", "הפרט", "מפורש", "דבר", "הבא", "בנדר", "ובנדבה", "אף", "כל", "הבא", "בנדר", "ובנדבה", "עולה", "ושלמים", "אין", "חטאת", "ואשם", "לא"]
def paragraph15 : List String := ["אלא", "לזבח", "רבויא", "הוא"]
def paragraph16 : List String := ["אימא", "לכל", "דשחיט", "ליה", "להוי", "כוותיה"]
def paragraph17 : List String := ["א\"ר", "אבין"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context9ap1 : List String := ["דוחין", "קדשים", "הנאכלים", "אצל", "קדשים", "הנאכלין", "ואין", "דוחין", "קדשים", "הנאכלין", "אצל", "קדשים", "שאינן", "נאכלין"]
inductive Target where
  | burnt | peace | sin | guilt
  deriving DecidableEq
def voluntary (c : Target) := c == .burnt || c == .peace
def eaten (c : Target) := c != .burnt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 51).take 2 = ["א\"ר", "אבין"]) else
  false

theorem textualCase (c : Target) :
    ((words.drop 0).take 3 = ["כלל", "ופרט", "וכלל"] ∧
     (words.drop 13).take 3 = ["שלא", "לשמו", "וכשר"] ∧
     (words.drop 26).take 4 = ["דבר", "הבא", "בנדר", "ובנדבה"] ∧
     (words.drop 35).take 6 = ["עולה", "ושלמים", "אין", "חטאת", "ואשם", "לא"] ∧
     (words.drop 41).take 4 = ["אלא", "לזבח", "רבויא", "הוא"]) ∧
    (voluntary c = false ↔ c = .sin ∨ c = .guilt) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Target) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 45).take 6 = ["אימא", "לכל", "דשחיט", "ליה", "להוי", "כוותיה"] ∧
     (words.drop 51).take 2 = ["א\"ר", "אבין"]) ∧
    (((context9ap1.drop 0).take 14 = ["דוחין", "קדשים", "הנאכלים", "אצל", "קדשים", "הנאכלין", "ואין", "דוחין", "קדשים", "הנאכלין", "אצל", "קדשים", "שאינן", "נאכלין"]) ∧ ((voluntary c = true ∧ eaten c = true) ↔ c = .peace)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DivertingThePaschalOffering

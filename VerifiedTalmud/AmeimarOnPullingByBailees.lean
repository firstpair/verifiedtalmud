import VerifiedTalmud.Catalog
/-! 79a:6–8. Leading it and it died in the owner’s domain, he is exempt; if he lifted it or took it out of the owner’s domain and it died, he is liable. The flags mark lifting and taking out. Ameimar raises the dilemma whether the Sages instituted pulling for bailees as they did for buyers; anyone the model marks as asking is he. -/
namespace Talmud.AmeimarOnPullingByBailees
open Catalog

def paragraph6 : List String := ["היה", "מושכו", "ויוצא", "ומת", "ברשות", "הבעלים", "פטור", "הגביהו", "או", "הוציאו", "מרשות", "בעלים", "ומת", "חייב"]
def paragraph7 : List String := ["נתנו", "לבכורות", "בנו", "או", "לבעל", "חוב", "לשומר", "חנם", "לשואל", "לנושא", "שכר", "ולשוכר", "והיה", "מושכו", "ומת", "ברשות", "הבעלים", "פטור", "הגביהו", "או", "שהוציאו", "מרשות", "הבעלים", "ומת", "חייב:"]
def paragraph8 : List String := ["גמ׳", "בעי", "אמימר", "תיקנו", "משיכה", "בשומרים", "או", "לא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev liable (lifted removed : Bool) : Bool := lifted || removed
abbrev asks (p : Person) : Bool := decide (p = «amemar»)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 40).take 2 = ["בעי", "אמימר"]) else
  false

theorem textualCase (l r : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 7).take 7 = ["הגביהו", "או", "הוציאו", "מרשות", "בעלים", "ומת", "חייב"]) ∧
    (liable false false = false ∧ liable true r = true ∧ liable l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem consequence  :
    (inPassage «amemar» = true ∧
     (words.drop 40).take 5 = ["בעי", "אמימר", "תיקנו", "משיכה", "בשומרים"]) ∧
    (∀ p : Person, asks p = true → p = «amemar») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AmeimarOnPullingByBailees

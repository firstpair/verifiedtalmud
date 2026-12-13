import VerifiedTalmud.Catalog
/-! 74a:2. Rav Ḥisda’s examples of baking and cooking distinguish a blanket same-day permission from a restricted reading concerning sorting alone. They do so only for use that day. If the two tests agree for every kind of work then the proposed use is deferred. Agreement for sorting alone leaves that timing question open. -/
namespace Talmud.UllasSameDayReading
open Catalog

def words : List String := ["ת\"ר", "היו", "לפניו", "מיני", "אוכלין", "בורר", "ואוכל", "בורר", "ומניח", "ולא", "יברור", "ואם", "בירר", "חייב", "חטאת", "מאי", "קאמר", "אמר", "עולא", "הכי", "קאמר", "בורר", "ואוכל", "לבו", "ביום", "ובורר", "ומניח", "לבו", "ביום", "ולמחר", "לא", "יברור", "ואם", "בירר", "חייב", "חטאת", "מתקיף", "לה", "רב", "חסדא", "וכי", "מותר", "לאפות", "לבו", "ביום", "וכי", "מותר", "לבשל", "לבו", "ביום"]

inductive Work where | sorting | cooking | baking deriving DecidableEq
def proposed (w : Work) (today : Bool) := decide (w = .sorting) && today
def generalized (_w : Work) (today : Bool) := today

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 18).take 1 = ["עולא"]) else
  if p = «rav-chisda» then decide ((words.drop 38).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (w : Work) (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 21).take 8 = ["בורר", "ואוכל", "לבו", "ביום", "ובורר", "ומניח", "לבו", "ביום"] ∧
     (words.drop 40).take 10 = ["וכי", "מותר", "לאפות", "לבו", "ביום", "וכי", "מותר", "לבשל", "לבו", "ביום"]) ∧
    (generalized w t ≠ proposed w t ↔ t = true ∧ w ≠ .sorting) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 29).take 3 = ["ולמחר", "לא", "יברור"] ∧
     (words.drop 36).take 9 = ["מתקיף", "לה", "רב", "חסדא", "וכי", "מותר", "לאפות", "לבו", "ביום"]) ∧
    ((∀ w, generalized w t = proposed w t) ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; specialize h .baking; cases t <;> simp [generalized, proposed] at *
  · intro h; subst t; intro w; cases w <;> decide

end Talmud.UllasSameDayReading

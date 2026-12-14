import VerifiedTalmud.Catalog
/-! 45b:22–23. For Rabbi Akiva the verse speaks of what goes wholly to the priest, which is the bread. The first flag is whether all goes to the priest; the second whether part goes to the altar. Ben Nannas stresses “to the Lord for the priest”: something partly for the Lord and partly for the priest, the sheep, whose portions are burned. Whatever is partly for the altar is not the bread. -/
namespace Talmud.WhollyForThePriestIsTheBread
open Catalog

def paragraph22 : List String := ["ואיבעית", "אימא", "בקרא", "גופיה", "קא", "מיפלגי", "(ויקרא", "כג,", "כ)", "קדש", "יהיו", "לה'", "לכהן", "ר\"ע", "סבר", "אי", "זהו", "דבר", "שכולו", "לכהן", "הוי", "אומר", "זה", "לחם"]
def paragraph23 : List String := ["ובן", "ננס", "מי", "כתיב", "קודש", "יהיו", "לכהן", "קודש", "יהיו", "לה'", "לכהן", "כתיב", "איזהו", "דבר", "שמקצתו", "לה'", "ומקצתו", "לכהן", "הוי", "אומר", "אלו", "כבשים"]

def words : List String := paragraph22 ++ paragraph23
abbrev isBread (allToPriest partToAltar : Bool) := allToPriest && !partToAltar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 2 = ["ר\"ע", "סבר"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 24).take 2 = ["ובן", "ננס"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 13).take 11 = ["ר\"ע", "סבר", "אי", "זהו", "דבר", "שכולו", "לכהן", "הוי", "אומר", "זה", "לחם"]) ∧
    (isBread true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 36).take 10 = ["איזהו", "דבר", "שמקצתו", "לה'", "ומקצתו", "לכהן", "הוי", "אומר", "אלו", "כבשים"]) ∧
    (isBread a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhollyForThePriestIsTheBread

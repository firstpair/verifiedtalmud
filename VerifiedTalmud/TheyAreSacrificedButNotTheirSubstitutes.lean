import VerifiedTalmud.Catalog
/-! 37b:3–4. “They” are sacrificed, but their substitutes are not. The first flag marks a substitute; the second that the original is a firstborn, an animal tithe or (as Rabbi Yosei HaGelili reads the verse) a Paschal offering. Substitutes of a firstborn and of the animal tithe, and their offspring for ever, are like the firstborn and tithe, and are eaten by the owners once blemished. -/
namespace Talmud.TheyAreSacrificedButNotTheirSubstitutes
open Catalog

def paragraph3 : List String := ["בשלמא", "לר'", "יוסי", "הגלילי", "דמוקי", "ליה", "נמי", "במעשר", "ופסח", "היינו", "דכתיב", "(במדבר", "יח,", "יז)", "לא", "תפדה", "(כי)", "קדש", "הם", "הם", "קריבין", "ואין", "תמורתן", "קריבה"]
def paragraph4 : List String := ["דתנן", "תמורת", "בכור", "ומעשר", "הן", "וולדן", "וולד", "ולדן", "עד", "סוף", "כל", "העולם", "הרי", "הן", "כבכור", "ומעשר", "ויאכלו", "במומן", "לבעלים"]

def words : List String := paragraph3 ++ paragraph4
abbrev offeredOnAltar (isSubstitute firstbornOrTithe : Bool) := !(isSubstitute && firstbornOrTithe)
abbrev eatenWithBlemish (isSubstitute firstbornOrTithe : Bool) := isSubstitute && firstbornOrTithe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 3 = ["לר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 19).take 5 = ["הם", "קריבין", "ואין", "תמורתן", "קריבה"]) ∧
    (offeredOnAltar false k = true ∧ offeredOnAltar true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 40).take 3 = ["ויאכלו", "במומן", "לבעלים"]) ∧
    (eatenWithBlemish true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheyAreSacrificedButNotTheirSubstitutes

import VerifiedTalmud.Catalog
/-! 111a:11. The employer keeps saying “go and return”, putting off payment without denying it. The first flag says he puts the worker off, the second that he refuses outright. He admits the money is owed and refuses to pay it: that is robbery, whether or not he also put the worker off. -/
namespace Talmud.GoAndReturnIsOppression
open Catalog

def words : List String := ["איזה", "הוא", "עושק", "ואיזהו", "גזל", "א\"ר", "חסדא", "(משלי", "ג,", "כח)", "לך", "ושוב", "לך", "ושוב", "זה", "הוא", "עושק", "יש", "לך", "בידי", "ואיני", "נותן", "לך", "זה", "הוא", "גזל"]

abbrev oppression (putsOff deniesOutright : Bool) : Bool := putsOff && !deniesOutright
abbrev robbery (putsOff deniesOutright : Bool) : Bool := deniesOutright

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["א\"ר", "חסדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 7 = ["לך", "ושוב", "לך", "ושוב", "זה", "הוא", "עושק"]) ∧
    (oppression true false = true ∧ oppression p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 17).take 9 = ["יש", "לך", "בידי", "ואיני", "נותן", "לך", "זה", "הוא", "גזל"]) ∧
    (robbery p true = true ∧ robbery true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GoAndReturnIsOppression

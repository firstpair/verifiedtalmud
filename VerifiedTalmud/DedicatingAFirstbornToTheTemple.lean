import VerifiedTalmud.Catalog
/-! 75b:8–9. The first flag says the animal is a firstborn, the second that it was dedicated to Temple upkeep. Rabbi Yosei bar Avin objects that the Torah says “you shall not redeem” a firstborn, so it is not redeemed even when dedicated. The first flag says the priest owned the right he dedicated, the second that he dedicated it. Rabbi Ami says one can transfer only what one owns, so a right he lacks passes nothing. -/
namespace Talmud.DedicatingAFirstbornToTheTemple
open Catalog

def paragraph8 : List String := ["מתקיף", "לה", "רבי", "יוסי", "בר", "אבין", "מה", "אילו", "אמר", "הפדו", "לי", "בכור", "שהתפיסו", "לבדק", "הבית", "כלום", "שומעין", "לו", "הפדו", "רחמנא", "אמר", "לא", "תפדה"]
def paragraph9 : List String := ["אלא", "א\"ר", "אמי", "כלום", "הקנה", "זה", "אלא", "מה", "שקנו", "לו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayRedeem (firstborn dedicated : Bool) : Bool := !firstborn && dedicated
abbrev transfers (ownedRight dedication : Bool) : Bool := ownedRight && dedication

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 2).take 4 = ["רבי", "יוסי", "בר", "אבין"]) else
  if p = «rabbi-ammi» then decide ((words.drop 25).take 2 = ["אמי", "כלום"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 5 = ["הפדו", "רחמנא", "אמר", "לא", "תפדה"]) ∧
    (mayRedeem true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 26).take 7 = ["כלום", "הקנה", "זה", "אלא", "מה", "שקנו", "לו:"]) ∧
    (transfers false d = false ∧ transfers true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DedicatingAFirstbornToTheTemple

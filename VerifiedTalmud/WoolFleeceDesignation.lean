import VerifiedTalmud.Catalog
/-! 50a:3–4. The flags record that the fleeces are merchandise and that they were designated. Rabbi Assi ben Shaul, a link in the chain, has no catalog entry, and Rabbi Yaakov is not identified. The teaching supports the reading that the Mishna concerns merchandise. Ravina, who gives that reading, has a namesake and is not modeled. -/
namespace Talmud.WoolFleeceDesignation
open Catalog

def paragraph3 : List String := ["איתמר", "נמי", "כי", "אתא", "רבין", "א\"ר", "יעקב", "א\"ר", "אסי", "בן", "שאול", "אמר", "רבי", "לא", "שנו", "אלא", "שלא", "יחדן", "להטמנה", "אבל", "יחדן", "להטמנה", "מטלטלין", "אותן"]
def paragraph4 : List String := ["רבינא", "אומר", "בשל", "הפתק", "שנו", "תניא", "נמי", "הכי", "גיזי", "צמר", "של", "הפתק", "אין", "מטלטלין", "אותן", "ואם", "התקינן", "בעל", "הבית", "להשתמש", "בהן", "מטלטלין", "אותן"]

def words : List String := paragraph3 ++ paragraph4
abbrev movable (stock prepared : Bool) := !stock || prepared

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 4).take 1 = ["רבין"]) else
  if p = «rabi» then decide ((words.drop 11).take 3 = ["אמר", "רבי", "לא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 11 = ["לא", "שנו", "אלא", "שלא", "יחדן", "להטמנה", "אבל", "יחדן", "להטמנה", "מטלטלין", "אותן"]) ∧
    (movable s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 39).take 8 = ["ואם", "התקינן", "בעל", "הבית", "להשתמש", "בהן", "מטלטלין", "אותן"]) ∧
    (movable true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WoolFleeceDesignation

import VerifiedTalmud.Catalog
/-! 5b:5–6. The same introductory word occurs twice at a distance of two words. The following nouns are different, even though the question treats the descriptions as equivalent. After removing the prefixed conjunction from the second noun, the terms for faces agree. The accompanying adjectives differ. -/
namespace Talmud.AbahuAndAbayeOnTheTwoFaces
open Catalog

def paragraph5 : List String := ["ומאי", "כרוב", "א\"ר", "אבהו", "כרביא", "שכן", "בבבל", "קורין", "לינוקא", "רביא"]
def paragraph6 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "דכתיב", "(יחזקאל", "י,", "יד)", "פני", "האחד", "פני", "הכרוב", "ופני", "השני", "פני", "אדם", "היינו", "כרוב", "היינו", "אדם", "אפי", "רברבי", "ואפי", "זוטרא"]

def words : List String := paragraph5 ++ paragraph6
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 26).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 1 = ["אבהו"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  if p = «ezekiel» then decide ((words.drop 15).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 18).take 4 = ["פני", "האחד", "פני", "הכרוב"] ∧
     (words.drop 22).take 4 = ["ופני", "השני", "פני", "אדם"] ∧
     (words.drop 26).take 4 = ["היינו", "כרוב", "היינו", "אדם"]) ∧
    (hits = [26, 28] ∧ hits.headD 0 + 2 = hits.getLast?.getD 0 ∧ words[hits.headD 0 + 1]? ≠ words[hits.headD 0 + 3]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 30).take 4 = ["אפי", "רברבי", "ואפי", "זוטרא"] ∧
     (words.drop 4).take 1 = ["כרביא"] ∧
     (words.drop 8).take 2 = ["לינוקא", "רביא"]) ∧
    (let a := (words.drop 30).take 2; let b := (words.drop 32).take 2; letters (a.headD "") = (letters (b.headD "")).tail ∧ a[1]? ≠ b[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbahuAndAbayeOnTheTwoFaces

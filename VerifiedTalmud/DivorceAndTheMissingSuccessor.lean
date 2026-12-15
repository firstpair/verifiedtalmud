import VerifiedTalmud.Catalog
/-! 43a:1–2. For the woman’s estate compare the two sages’ common reading with continuing marriage. Count a living husband only while married and assume no other basis for his claim. Contrast the opening heirless case with divorce. Another eligible successor still supplies a claimant. -/
namespace Talmud.DivorceAndTheMissingSuccessor
open Catalog

def paragraph1 : List String := ["או", "גיורת", "זכה"]
def paragraph2 : List String := ["אמר", "רבה", "בגרושה", "וכן", "אמר", "ר\"נ", "בגרושה"]

def words : List String := paragraph1 ++ paragraph2
abbrev claimant (divorced living other : Bool) := (!divorced && living) || other

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 1 = ["רבה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 1 = ["ר\"נ"]) else
  false

theorem textualCase (l o : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 7 = ["אמר", "רבה", "בגרושה", "וכן", "אמר", "ר\"נ", "בגרושה"]) ∧
    («rabbah-b-nachmani» ≠ «rav-nachman-b-yaakov» ∧ (claimant false l o ≠ claimant true l o ↔ l = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases o <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["או", "גיורת", "זכה"] ∧
     (words.drop 3).take 3 = ["אמר", "רבה", "בגרושה"]) ∧
    (claimant true l true = true ∧ claimant true l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DivorceAndTheMissingSuccessor

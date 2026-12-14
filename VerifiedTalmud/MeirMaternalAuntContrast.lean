import VerifiedTalmud.Catalog
/-! 58a:2–3. Within these three stated family cases the second flag denotes the maternal side of the sibling link. Compare the reported requirement to separate. On Rabbi Meir’s classification the two sides give identical outcomes only for the mother’s sister among these examples. -/
namespace Talmud.MeirMaternalAuntContrast
open Catalog

def paragraph2 : List String := ["הא", "כיצד", "נשא", "אחותו", "מן", "האם", "יוציא", "מן", "האב", "יקיים", "אחות", "האב", "מן", "האם", "יוציא", "מן", "האב", "יקיים"]
def paragraph3 : List String := ["אחות", "האם", "מן", "האם", "יוציא", "אחות", "האם", "מן", "האב", "ר\"מ", "אומר", "יוציא", "וחכ\"א", "יקיים", "שהיה", "ר\"מ", "אומר", "כל", "ערוה", "שהיא", "משום", "שאר", "אם", "יוציא", "משום", "שאר", "האב", "יקיים"]

def words : List String := paragraph2 ++ paragraph3
inductive Relation where
 | sister | paternalAunt | maternalAunt
 deriving DecidableEq
def meir (r : Relation) (maternal : Bool) := maternal || decide (r = .maternalAunt)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 27).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (r : Relation) (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 8 = ["אחות", "האב", "מן", "האם", "יוציא", "מן", "האב", "יקיים"] ∧
     (words.drop 23).take 9 = ["אחות", "האם", "מן", "האב", "ר\"מ", "אומר", "יוציא", "וחכ\"א", "יקיים"]) ∧
    (meir r m ≠ m ↔ r = .maternalAunt ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

theorem consequence (r : Relation) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 5 = ["אחות", "האם", "מן", "האם", "יוציא"] ∧
     (words.drop 32).take 10 = ["שהיה", "ר\"מ", "אומר", "כל", "ערוה", "שהיא", "משום", "שאר", "אם", "יוציא"]) ∧
    (meir r false = meir r true ↔ r = .maternalAunt) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MeirMaternalAuntContrast

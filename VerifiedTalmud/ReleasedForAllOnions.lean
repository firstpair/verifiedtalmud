import VerifiedTalmud.Catalog
/-! 66a:6. The first flag marks that the reason for the vow is refuted for one kind, the second another kind of the same food. Once refuted for aged wine, it is released for all wine. The flags are as above. Rabbi Meir (ר״מ) released the vow for all onions once kufri onions were shown good for the heart; without a refuted reason nothing is released. -/
namespace Talmud.ReleasedForAllOnions
open Catalog

def words : List String := ["קונם", "יין", "שאני", "טועם", "שהיין", "רע", "למעיים", "אמרו", "לו", "והלא", "המיושן", "יפה", "למעיים", "הותר", "במיושן", "ולא", "במיושן", "בלבד", "הותר", "אלא", "בכל", "היין", "קונם", "בצל", "שאני", "טועם", "שהבצל", "רע", "ללב", "אמרו", "לו", "הלא", "הכופרי", "יפה", "ללב", "הותר", "בכופרי", "ולא", "בכופרי", "בלבד", "הותר", "אלא", "בכל", "הבצלים", "מעשה", "היה", "והתירו", "ר\"מ", "בכל", "הבצלים"]

abbrev releasedFor (reasonRefuted otherKind : Bool) : Bool := reasonRefuted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 46).take 2 = ["והתירו", "ר\"מ"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 9 = ["הותר", "במיושן", "ולא", "במיושן", "בלבד", "הותר", "אלא", "בכל", "היין"]) ∧
    (releasedFor true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 44).take 6 = ["מעשה", "היה", "והתירו", "ר\"מ", "בכל", "הבצלים"]) ∧
    (releasedFor false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ReleasedForAllOnions

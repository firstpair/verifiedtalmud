import VerifiedTalmud.Catalog
/-! 57b:1–3. The numbers are the downward and upward sprinklings. Seven downward for the bull, then one upward and seven downward for the goat, fifteen in all. The number counts the cups. He presents from one, then from the other, then again from the first: three sets for two cups. -/
namespace Talmud.SprinklingsForBullAndGoat
open Catalog

def paragraph1 : List String := ["אלא", "אמר", "רבא", "נותן", "שבע", "למטה", "לשם", "פר", "וחוזר", "ונותן", "אחת", "למעלה", "ושבע", "למטה", "לשם", "שעיר"]
def paragraph2 : List String := ["נתערבו", "לו", "כוסות", "בכוסות", "נותן", "וחוזר", "ונותן"]
def paragraph3 : List String := ["וחוזר", "ונותן", "שלשה", "פעמים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev total (down up : Nat) : Nat := down + up + down
abbrev setsNeeded (cups : Nat) : Nat := cups + 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבא", "נותן"]) else
  false

theorem textualCase (d u : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 13 = ["נותן", "שבע", "למטה", "לשם", "פר", "וחוזר", "ונותן", "אחת", "למעלה", "ושבע", "למטה", "לשם", "שעיר"]) ∧
    (total d u = 2 * d + u ∧ total 7 1 = 15) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 4 = ["וחוזר", "ונותן", "שלשה", "פעמים"]) ∧
    (setsNeeded 2 = 3 ∧ c < setsNeeded c) := by
  refine ⟨by decide, ?_⟩
  unfold setsNeeded
  omega

end Talmud.SprinklingsForBullAndGoat

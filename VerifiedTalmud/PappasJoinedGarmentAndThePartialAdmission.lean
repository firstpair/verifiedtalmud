import VerifiedTalmud.Catalog
/-! 100b:1. Zero denotes distinct objects. A smaller quantity alone cannot make the admission part of the same claim. One denotes a shared object. Count admitted pieces and disputed additional pieces of that garment separately. -/
namespace Talmud.PappasJoinedGarmentAndThePartialAdmission
open Catalog

def words : List String := ["כסות", "מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו", "לא", "טענו", "כדאמר", "רב", "פפא", "בדיילפי", "הכא", "נמי", "בדיילפי"]

abbrev partialClaim (joined claimed admitted : Nat) := joined = 1 ∧ 0 < admitted ∧ admitted < claimed

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 12).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c a : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 10 = ["מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו", "לא", "טענו"]) ∧
    (¬ partialClaim 0 c a) := by
  refine ⟨by decide, ?_⟩
  unfold partialClaim; omega

theorem consequence (a d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 7 = ["כדאמר", "רב", "פפא", "בדיילפי", "הכא", "נמי", "בדיילפי"]) ∧
    (partialClaim 1 (a+d) a ↔ 0 < a ∧ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold partialClaim; omega

end Talmud.PappasJoinedGarmentAndThePartialAdmission

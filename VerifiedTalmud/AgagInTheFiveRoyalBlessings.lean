import VerifiedTalmud.Catalog
/-! 105b:18. Follow Rabbi Yohanan’s account of Balaam at 105b:17. Encode each intended denial as false and reverse its polarity. The comparison with Agag occupies the fourth position, concerning strength. Under the proposed reversal, the last two distinguish strength and awe. Flipping the five affirmative readings again recovers the full series of denials. -/
namespace Talmud.AgagInTheFiveRoyalBlessings
open Catalog

def words : List String := ["לא", "יהיו", "להם", "מלכים", "בעלי", "קומה", "כארזים", "עלי", "מים", "לא", "יהיה", "להם", "מלך", "בן", "מלך", "יזל", "מים", "מדליו", "לא", "תהא", "מלכותן", "שולטת", "באומות", "וזרעו", "במים", "רבים", "לא", "תהא", "עזה", "מלכותן", "וירם", "מאגג", "מלכו", "לא", "תהא", "אימת", "מלכותן", "ותנשא", "מלכותו"]

abbrev petitions1541 (stature succession rule strength awe : Bool) := [stature,succession,rule,strength,awe]
abbrev spoken1541 (xs : List Bool) := xs.map Bool.not

def inPassage (p : Person) : Bool :=
  if p = «agag» then decide ((words.drop 31).take 1 = ["מאגג"]) else
  false

theorem textualCase (a b c d e : Bool) :
    (inPassage «agag» = true ∧
     (words.drop 0).take 9 = ["לא", "יהיו", "להם", "מלכים", "בעלי", "קומה", "כארזים", "עלי", "מים"] ∧
     (words.drop 9).take 9 = ["לא", "יהיה", "להם", "מלך", "בן", "מלך", "יזל", "מים", "מדליו"] ∧
     (words.drop 18).take 8 = ["לא", "תהא", "מלכותן", "שולטת", "באומות", "וזרעו", "במים", "רבים"] ∧
     (words.drop 26).take 7 = ["לא", "תהא", "עזה", "מלכותן", "וירם", "מאגג", "מלכו"] ∧
     (words.drop 33).take 6 = ["לא", "תהא", "אימת", "מלכותן", "ותנשא", "מלכותו"]) ∧
    ((spoken1541 (petitions1541 a b c d e))[3]? = some true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem consequence  :
    (inPassage «agag» = true ∧
     (words.drop 26).take 7 = ["לא", "תהא", "עזה", "מלכותן", "וירם", "מאגג", "מלכו"] ∧
     (words.drop 33).take 6 = ["לא", "תהא", "אימת", "מלכותן", "ותנשא", "מלכותו"]) ∧
    (spoken1541 (petitions1541 false false false false false) = List.replicate 5 true ∧ spoken1541 (List.replicate 5 true) = List.replicate 5 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgagInTheFiveRoyalBlessings

import VerifiedTalmud.Catalog
/-! 12a:15–17. The flags mark a priest (not a king), anointing with the anointing oil (not added garments), and no anointed priest above him (not the priest anointed for war). All three are needed. Rava explains the inference by the most distinguished thigh. The flags mark the anointed priest and an error in a ruling. One might have thought a king brings a goat for an unwitting act and a bull for a hidden ruling; the baraita teaches that only the anointed priest brings the bull. -/
namespace Talmud.AnointedPriestNotKingNorWarPriest
open Catalog

def paragraph15 : List String := ["המשוח", "בשמן", "המשחה", "וכו':", "ת\"ר", "משיח", "יכול", "מלך", "ת\"ל", "כהן", "אי", "כהן", "יכול", "מרובה", "בגדים", "ת\"ל", "משיח", "אי", "משיח", "יכול", "משוח", "מלחמה", "תלמוד", "לומר", "והכהן", "המשיח", "שאינו", "משיח", "על", "גביו"]
def paragraph16 : List String := ["מאי", "משמע", "כדאמר", "רבא", "הירך", "המיומנת", "שבירך", "הכא", "נמי", "המשיח", "המיומן", "שבמשוחים"]
def paragraph17 : List String := ["אמר", "מר", "משיח", "יכול", "מלך", "מלך", "פר", "הוא", "דמייתי", "שעיר", "הוא", "דמייתי", "איצטריך", "ס\"ד", "אמינא", "על", "שגגת", "מעשה", "יביא", "שעיר", "על", "העלם", "דבר", "יביא", "פר", "קמ\"ל:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev isAnointedPriest (priest anointedWithOil noneAbove : Bool) := priest && anointedWithOil && noneAbove
abbrev bringsBull (anointedPriest erredInRuling : Bool) := anointedPriest && erredInRuling

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 33).take 1 = ["רבא"]) else
  false

theorem textualCase (a n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 8 = ["תלמוד", "לומר", "והכהן", "המשיח", "שאינו", "משיח", "על", "גביו"]) ∧
    (isAnointedPriest false a n = false ∧ isAnointedPriest true false n = false ∧ isAnointedPriest true true false = false ∧ isAnointedPriest true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

theorem consequence (a e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 62).take 5 = ["על", "העלם", "דבר", "יביא", "פר"]) ∧
    (bringsBull true true = true ∧ bringsBull false e = false ∧ bringsBull a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

end Talmud.AnointedPriestNotKingNorWarPriest

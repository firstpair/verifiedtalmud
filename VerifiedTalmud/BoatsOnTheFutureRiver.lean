import VerifiedTalmud.Catalog
/-! 77b:15. The verses exclude swimming (“waters to swim in”), a small boat (“no galley with oars”) and a large ship (“no gallant ship”). The flags mark the three means; the river cannot be crossed by any of them. Rav Yosef (rav-yosef-b-chiyya) renders: no fishermen’s boat shall go in it, nor a great ship pass. The flag marks the fishermen’s boat. -/
namespace Talmud.BoatsOnTheFutureRiver
open Catalog

def words : List String := ["יכול", "יעבירנו", "בסיחוי", "ת\"ל", "(יחזקאל", "מז,", "ה)", "כי", "גאו", "המים", "מי", "שחו", "מאי", "מי", "שחו", "שיוטא", "שכן", "קורין", "לשייטא", "סייחא", "יכול", "יעבירנו", "בבורני", "קטנה", "ת\"ל", "(ישעיהו", "לג,", "כא)", "בל", "תלך", "בו", "אני", "שיט", "יכול", "יעבירנו", "בבורני", "גדולה", "ת\"ל", "(ישעיהו", "לג,", "כא)", "וצי", "אדיר", "לא", "יעברנו", "מאי", "משמע", "כדמתרגם", "רב", "יוסף", "לא", "תזיל", "ביה", "בספינת", "ציידין", "ובורני", "רבתי", "לא", "תגוזינה"]

abbrev crossable (swim smallBoat largeShip : Bool) : Bool := !swim && !smallBoat && !largeShip
abbrev targum (p : Person) (fishingBoat : Bool) : Bool := decide (p = «rav-yosef-b-chiyya») && fishingBoat

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 48).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s b l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 12 = ["יכול", "יעבירנו", "בסיחוי", "ת\"ל", "(יחזקאל", "מז,", "ה)", "כי", "גאו", "המים", "מי", "שחו"]) ∧
    (crossable false false false = true ∧ crossable true b l = false ∧ crossable s true l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> cases l <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 47).take 8 = ["כדמתרגם", "רב", "יוסף", "לא", "תזיל", "ביה", "בספינת", "ציידין"]) ∧
    (targum «rav-yosef-b-chiyya» f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BoatsOnTheFutureRiver

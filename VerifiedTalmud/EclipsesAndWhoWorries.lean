import VerifiedTalmud.Catalog
/-! 29a:9–10. The flags mark the teacher’s strap and a pupil used to beatings. Israel, experienced in blows, takes any sign as aimed at it, as the pupil beaten every day is the one who worries. The flags mark an eclipse of the sun and a people that counts by the moon. A lunar eclipse is a bad omen for Israel, which counts by the moon; a solar one for the nations, which count by the sun. -/
namespace Talmud.EclipsesAndWhoWorries
open Catalog

def paragraph9 : List String := ["תניא", "רבי", "מאיר", "אומר", "כל", "זמן", "שמאורות", "לוקין", "סימן", "רע", "לשונאיהם", "של", "ישראל", "מפני", "שמלומדין", "במכותיהן", "משל", "לסופר", "שבא", "לבית", "הספר", "ורצועה", "בידו", "מי", "דואג", "מי", "שרגיל", "ללקות", "בכל", "יום", "ויום", "הוא", "דואג"]
def paragraph10 : List String := ["תנו", "רבנן", "בזמן", "שהחמה", "לוקה", "סימן", "רע", "לעובדי", "כוכבים", "לבנה", "לוקה", "סימן", "רע", "לשונאיהם", "של", "ישראל", "מפני", "שישראל", "מונין", "ללבנה", "ועובדי", "כוכבים", "לחמה", "לוקה", "במזרח", "סימן", "רע", "ליושבי", "מזרח", "במערב", "סימן", "רע", "ליושבי", "מערב", "באמצע", "הרקיע", "סימן", "רע", "לכל", "העולם", "כולו"]

def words : List String := paragraph9 ++ paragraph10
abbrev worries (strapSeen usedToBlows : Bool) := strapSeen && usedToBlows
abbrev omenForIsrael (sunEclipse countsByMoon : Bool) := !sunEclipse && countsByMoon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 8 = ["מי", "שרגיל", "ללקות", "בכל", "יום", "ויום", "הוא", "דואג"]) ∧
    (worries true true = true ∧ worries s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 49).take 4 = ["מפני", "שישראל", "מונין", "ללבנה"]) ∧
    (omenForIsrael false true = true ∧ omenForIsrael true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EclipsesAndWhoWorries

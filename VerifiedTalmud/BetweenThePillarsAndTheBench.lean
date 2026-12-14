import VerifiedTalmud.Catalog
/-! 7a:4–5. The first flag marks that the multitudes tread there; the second that they can walk through directly. Without direct passage it is a karmelit even though the crowd treads it. The first flag selects the view that the space between the pillars is a karmelit; the second marks the bench. On that view the bench follows a fortiori; on Rav Yehuda’s view (reported by Rabbi Zeira) the bench is a karmelit because its use is inconvenient. Rav Yehuda is taken as Rav Yehuda bar Yeḥezkel, Rabbi Zeira’s teacher. -/
namespace Talmud.BetweenThePillarsAndTheBench
open Catalog

def paragraph4 : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "בין", "העמודין", "נידון", "ככרמלית", "מ\"ט", "אף", "על", "גב", "דדרסי", "בה", "רבים", "כיון", "דלא", "מסתגי", "להו", "בהדיא", "ככרמלית", "דמיא", "אמר", "ר'", "זירא", "אמר", "רב", "יהודה", "איצטבא", "שלפני", "העמודים", "נידון", "ככרמלית"]
def paragraph5 : List String := ["למ\"ד", "בין", "העמודים", "כ\"ש", "איצטבא", "למ\"ד", "איצטבא", "איצטבא", "הוא", "דלא", "ניחא", "תשמישתיה", "אבל", "בין", "העמודים", "דניחא", "תשמישתיה", "לא", "לישנא", "אחרינא", "אבל", "בין", "העמודין", "דזימנין", "דדרסי", "ליה", "רבים", "כרה\"ר", "דמיא"]

def words : List String := paragraph4 ++ paragraph5
abbrev pillarsKarmelit (crowdTreads directPassage : Bool) := !directPassage || (crowdTreads && !directPassage)
abbrev benchOrPillars (pillarView isBench : Bool) := isBench || pillarView

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["יוחנן", "בין", "העמודין"]) else
  if p = «rav-zera» then decide ((words.drop 24).take 6 = ["אמר", "ר'", "זירא", "אמר", "רב", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 27).take 4 = ["אמר", "רב", "יהודה", "איצטבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["בין", "העמודין", "נידון", "ככרמלית"]) ∧
    (pillarsKarmelit c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 42).take 5 = ["איצטבא", "הוא", "דלא", "ניחא", "תשמישתיה"]) ∧
    (benchOrPillars v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BetweenThePillarsAndTheBench

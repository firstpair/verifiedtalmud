import VerifiedTalmud.Catalog
/-! 176a:16–17. The flag marks a guarantee given while the debtor was being throttled. The report in Rabbi Yoḥanan’s name applies Rabbi Yishmael’s view to both cases. The second flag records an act of acquisition. The inference about an ordinary guarantor is the Gemara’s. Rav Naḥman’s contrary view begins at the end of the span. -/
namespace Talmud.StrangledGuarantor
open Catalog

def paragraph16 : List String := ["הלכה", "כמותו", "או", "אין", "הלכה", "כמותו", "תא", "שמע", "דכי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "חלוק", "היה", "רבי", "ישמעאל", "אף", "בחנוק", "והלכה", "כמותו", "אף", "בחנוק"]
def paragraph17 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "חנוק", "וקנו", "מידו", "משתעבד", "מכלל", "דערב", "בעלמא", "לא", "בעי", "קנין", "ופליגא", "דרב", "נחמן", "דאמר", "רב", "נחמן"]

def words : List String := paragraph16 ++ paragraph17
abbrev ravinReport (_strangling : Bool) := true
abbrev shmuelBound (strangling kinyan : Bool) := !strangling || kinyan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 17).take 1 = ["ישמעאל"]) else
  if p = «ravin» then decide ((words.drop 10).take 1 = ["רבין"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 1 = ["שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 41).take 1 = ["נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 14).take 10 = ["חלוק", "היה", "רבי", "ישמעאל", "אף", "בחנוק", "והלכה", "כמותו", "אף", "בחנוק"]) ∧
    (ravinReport s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 29).take 4 = ["חנוק", "וקנו", "מידו", "משתעבד"] ∧
     (words.drop 33).take 6 = ["מכלל", "דערב", "בעלמא", "לא", "בעי", "קנין"]) ∧
    ((shmuelBound true k = true ↔ k = true) ∧ shmuelBound false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.StrangledGuarantor

import VerifiedTalmud.Catalog
/-! 26a:3–5. The first flag marks the early period; the second marks a trader in seventh-year produce rather than a gatherer. Rabbi Shimon of the mishna is taken as Rabbi Shimon bar Yoḥai. In the later period both gatherers and traders are disqualified. -/
namespace Talmud.SeventhYearGatherersAsWitnesses
open Catalog

def paragraph3 : List String := ["א\"ר", "שמעון", "בתחילה", "היו", "קוראין", "אותן", "אוספי", "שביעית:"]
def paragraph4 : List String := ["מאי", "קאמר", "אמר", "רב", "יהודה", "ה\"ק", "בתחילה", "היו", "אומרים", "אוספי", "שביעית", "כשרין", "סוחרין", "פסולין"]
def paragraph5 : List String := ["משרבו", "ממציאי", "מעות", "לעניים", "ואזלי", "עניים", "ואספי", "להו", "ומייתו", "חזרו", "לומר", "אחד", "זה", "ואחד", "זה", "פסולין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev validWitness (early trader : Bool) : Bool := early && !trader

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["שמעון"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 5 = ["אוספי", "שביעית", "כשרין", "סוחרין", "פסולין"]) ∧
    (validWitness true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 31).take 7 = ["חזרו", "לומר", "אחד", "זה", "ואחד", "זה", "פסולין"]) ∧
    (validWitness false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SeventhYearGatherersAsWitnesses

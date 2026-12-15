import VerifiedTalmud.Catalog
/-! 24b:16–17. Name 1 is “gatherers of the seventh year”, name 2 “merchants of the seventh year”; the flag says whether the oppressive tax collectors had grown many. Rabbi Shimon (in the mishna, taken as Rabbi Shimon bar Yoḥai) says the name changed once they multiplied. First flag: he engages in a listed practice; second: he has another occupation. Rabbi Yehuda (the Tanna rabbi-yehudah-b-ilai) disqualifies him only when this is his sole occupation. -/
namespace Talmud.GatherersBecameMerchantsOfTheSeventhYear
open Catalog

def paragraph16 : List String := ["אמר", "רבי", "שמעון", "בתחילה", "היו", "קורין", "אותן", "אוספי", "שביעית", "משרבו", "האנסין", "חזרו", "לקרותן", "סוחרי", "שביעית"]
def paragraph17 : List String := ["א\"ר", "יהודה", "אימתי", "בזמן", "שאין", "להן", "אומנות", "אלא", "הוא", "אבל", "יש", "להן", "אומנות", "שלא", "הוא", "כשרין:"]

def words : List String := paragraph16 ++ paragraph17
abbrev label (oppressorsMany : Bool) : Nat := if oppressorsMany then 2 else 1
abbrev disqualified (trader otherTrade : Bool) : Bool := trader && !otherTrade

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 1 = ["יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 6 = ["משרבו", "האנסין", "חזרו", "לקרותן", "סוחרי", "שביעית"]) ∧
    (label false = 1 ∧ label true = 2 ∧ (label o = 2 → o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["אבל", "יש", "להן", "אומנות", "שלא", "הוא"]) ∧
    (disqualified true false = true ∧ disqualified t true = false ∧ disqualified false o = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases o <;> decide

end Talmud.GatherersBecameMerchantsOfTheSeventhYear

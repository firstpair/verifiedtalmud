import VerifiedTalmud.Catalog
/-! 26a:6–7. Following the question of Raḥava’s children, compare the two categories before the tax pressure described here. Use the tax situation illustrated by Rabbi Yannai’s proclamation. False for merchant denotes a gatherer. -/
namespace Talmud.TaxPressureAndSeventhYearGathering
open Catalog

def paragraph6 : List String := ["קשו", "בה", "בני", "רחבה", "האי", "משרבו", "האנסים", "משרבו", "התגרין", "מיבעי", "ליה"]
def paragraph7 : List String := ["אלא", "בתחילה", "היו", "אומרים", "אחד", "זה", "ואחד", "זה", "פסולין", "משרבו", "האנסין", "ומאי", "נינהו", "ארנונא", "כדמכריז", "רבי", "ינאי", "פוקו", "וזרעו", "בשביעית", "משום", "ארנונא", "חזרו", "לומר", "אוספין", "כשרין", "סוחרין", "פסולין"]

def words : List String := paragraph6 ++ paragraph7
abbrev disqualified (after merchant : Bool) := !after || merchant

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 3).take 1 = ["רחבה"]) else
  if p = «rabbi-yannai» then decide ((words.drop 26).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 4 = ["קשו", "בה", "בני", "רחבה"] ∧
     (words.drop 5).take 6 = ["משרבו", "האנסים", "משרבו", "התגרין", "מיבעי", "ליה"] ∧
     (words.drop 12).take 8 = ["בתחילה", "היו", "אומרים", "אחד", "זה", "ואחד", "זה", "פסולין"]) ∧
    (disqualified false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 25).take 8 = ["כדמכריז", "רבי", "ינאי", "פוקו", "וזרעו", "בשביעית", "משום", "ארנונא"] ∧
     (words.drop 33).take 6 = ["חזרו", "לומר", "אוספין", "כשרין", "סוחרין", "פסולין"]) ∧
    (disqualified true m ≠ disqualified false m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TaxPressureAndSeventhYearGathering

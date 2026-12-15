import VerifiedTalmud.Catalog
/-! 52b:9. The first flag marks the view of Rabbi Yehuda HaNasi, the second betrothal for ordinary marriage rather than levirate marriage. On his view she needs a bill only if betrothed for ordinary marriage. The flags are as before. The Rabbis require a bill of divorce either way. -/
namespace Talmud.BetrothalOfTheYevamaAfterHalitza
open Catalog

def words : List String := ["תניא", "אידך", "החולץ", "ליבמתו", "וחזר", "וקדשה", "רבי", "אומר", "אם", "קדשה", "לשום", "אישות", "צריכה", "הימנו", "גט", "לשום", "יבמות", "אין", "צריכה", "הימנו", "גט", "וחכמים", "אומרים", "בין", "שקדשה", "לשום", "אישות", "בין", "שקדשה", "לשום", "יבמות", "צריכה", "הימנו", "גט"]

abbrev needsGet (rabbiView forMarriage : Bool) : Bool := !rabbiView || forMarriage

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 7 = ["אם", "קדשה", "לשום", "אישות", "צריכה", "הימנו", "גט"]) ∧
    (needsGet true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 23).take 8 = ["בין", "שקדשה", "לשום", "אישות", "בין", "שקדשה", "לשום", "יבמות"]) ∧
    (needsGet false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BetrothalOfTheYevamaAfterHalitza

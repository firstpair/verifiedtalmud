import VerifiedTalmud.Catalog
/-! 53b:1–2. The first flag says the offering is an inner sin offering, the second that the ruling follows the school of Rabbi Yishmael, which the baraita says Rabbi Shimon ben Yoḥai shares: both the inner and the outer sin offering go to the western base. Each placement is put on a corner of the altar so that it reaches two sides; two placements therefore cover the four sides that the mishna counts. -/
namespace Talmud.WesternBaseForBothSinOfferings
open Catalog

def paragraph1 : List String := ["תנא", "דבי", "ר'", "ישמעאל", "כרבי", "שמעון", "בן", "יוחי", "אומרים", "זה", "וזה", "יסוד", "מערבי", "וסימניך", "משכו", "גברי", "לגברא:"]
def paragraph2 : List String := ["מתני׳", "העולה", "קדשי", "קדשים", "שחיטתה", "בצפון", "וקיבול", "דמה", "בכלי", "שרת", "בצפון", "ודמה", "טעון", "שתי", "מתנות", "שהן", "ארבע", "וטעונה", "הפשט", "וניתוח", "וכליל", "לאשים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev sidesCovered (placements : Nat) : Nat := 2 * placements
abbrev westernBase (inner yishmaelSchool : Bool) : Bool := inner || yishmaelSchool

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 4 = ["כרבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 4 = ["זה", "וזה", "יסוד", "מערבי"]) ∧
    (westernBase false true = true ∧ westernBase i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 6 = ["ודמה", "טעון", "שתי", "מתנות", "שהן", "ארבע"]) ∧
    (sidesCovered n = 2 * n ∧ sidesCovered 2 = 4) := by
  refine ⟨by decide, ?_⟩
  unfold sidesCovered
  omega

end Talmud.WesternBaseForBothSinOfferings

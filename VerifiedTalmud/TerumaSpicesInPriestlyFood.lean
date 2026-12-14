import VerifiedTalmud.Catalog
/-! 90b:13. Rabbi Shimon lets them add non-sacred spices and teruma spices; the first flag marks Rabbi Meir’s view, the second a teruma spice. ר"ש in this mishna is taken as Rabbi Shimon bar Yoḥai. So as not to bring the teruma to disqualification when the sacrificial meat becomes leftover; in his view only the teruma spice is barred. -/
namespace Talmud.TerumaSpicesInPriestlyFood
open Catalog

def words : List String := ["וכולן", "הכהנים", "רשאין", "לשנות", "באכילתן", "לאכלן", "צלוין", "ושלוקין", "ומבושלין", "לתת", "לתוכו", "תבלי", "חולין", "ותבלי", "תרומה", "דברי", "ר\"ש", "ר\"מ", "אומר", "לא", "יתן", "לתוכו", "תבלי", "תרומה", "שלא", "יביא", "התרומה", "לידי", "פסול:"]

abbrev mayAdd (meirView terumaSpice : Bool) : Bool := !(meirView && terumaSpice)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 1 = ["ר\"ש"]) else
  if p = «rabbi-meir» then decide ((words.drop 17).take 2 = ["ר\"מ", "אומר"]) else
  false

theorem textualCase (t m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 6 = ["לתת", "לתוכו", "תבלי", "חולין", "ותבלי", "תרומה"]) ∧
    (mayAdd false t = true ∧ mayAdd m false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 5 = ["שלא", "יביא", "התרומה", "לידי", "פסול:"]) ∧
    (mayAdd true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TerumaSpicesInPriestlyFood

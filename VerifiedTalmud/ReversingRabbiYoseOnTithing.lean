import VerifiedTalmud.Catalog
/-! 37b:2–3. As taught, Rabbi Yosei says he need not tithe it; the flag marks the reversed version. The Rabbis say he must tithe, and the Gemara reverses the attributions so Rabbi Yosei is consistent in rejecting retroactive designation. -/
namespace Talmud.ReversingRabbiYoseOnTithing
open Catalog

def paragraph2 : List String := ["ואכתי", "סבר", "ר'", "יוסי", "אין", "ברירה", "והתניא", "עם", "הארץ", "שאמר", "לחבר", "קח", "לי", "אגודה", "אחת", "של", "ירק", "או", "גלוסקא", "אחת", "אינו", "צריך", "לעשר", "דברי", "רבי", "יוסי"]
def paragraph3 : List String := ["וחכ\"א", "צריך", "לעשר", "איפוך"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustTithe (sage : Person) (reversed : Bool) : Bool := if sage = «rabbi-yose-b-chalafta» then reversed else !reversed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 24).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 6 = ["אינו", "צריך", "לעשר", "דברי", "רבי", "יוסי"]) ∧
    (mustTithe «rabbi-yose-b-chalafta» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 4 = ["וחכ\"א", "צריך", "לעשר", "איפוך"]) ∧
    (mustTithe «rabbi-yose-b-chalafta» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversingRabbiYoseOnTithing

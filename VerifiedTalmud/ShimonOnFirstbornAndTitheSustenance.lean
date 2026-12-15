import VerifiedTalmud.Catalog
/-! 21a:3–5. All disqualified consecrated animals are sold, slaughtered and weighed in the market, except the firstborn and the animal tithe. The flag marks those two. Rabbi Shimon (in the mishna, Shimon bar Yoḥai) explains: the firstborn and tithe have sustenance in their place, while other offerings keep their sanctity even when blemished. -/
namespace Talmud.ShimonOnFirstbornAndTitheSustenance
open Catalog

def paragraph3 : List String := ["מה", "בין", "בכור", "ומעשר", "לבין", "כל", "הקדשים", "שכל", "הקדשים", "נמכרים", "באיטלז", "ונשחטין", "באיטלז", "ונשקלין", "בליטרא", "חוץ", "מן", "הבכור", "והמעשר"]
def paragraph4 : List String := ["ויש", "להן", "פדיון", "ולתמורותיהן", "פדיון", "חוץ", "מן", "הבכור", "והמעשר", "ובאין", "מחוצה", "לארץ", "חוץ", "מן", "הבכור", "והמעשר", "שאם", "באו", "תמימים", "יקרבו", "ואם", "בעלי", "מומין", "יאכלו", "במומן", "לבעלים"]
def paragraph5 : List String := ["א\"ר", "שמעון", "מה", "טעם", "שהבכור", "והמעשר", "יש", "להן", "פרנסה", "ממקומן", "ושאר", "כל", "הקדשים", "אע\"פ", "שנולד", "בהם", "מום", "הרי", "אלו", "בקדושתן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev soldInMarket (firstbornOrTithe : Bool) : Bool := !firstbornOrTithe
abbrev reason (p : Person) (firstbornOrTithe : Bool) : String := if p = «shimon-bar-yochai» ∧ firstbornOrTithe = true then "sustenance in its place" else "keeps its sanctity"

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 45).take 2 = ["א\"ר", "שמעון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 12 = ["שכל", "הקדשים", "נמכרים", "באיטלז", "ונשחטין", "באיטלז", "ונשקלין", "בליטרא", "חוץ", "מן", "הבכור", "והמעשר"]) ∧
    (soldInMarket f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 6 = ["שהבכור", "והמעשר", "יש", "להן", "פרנסה", "ממקומן"]) ∧
    (reason «shimon-bar-yochai» true = "sustenance in its place" ∧ reason «shimon-bar-yochai» false = "keeps its sanctity") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonOnFirstbornAndTitheSustenance

import VerifiedTalmud.Catalog
/-! 30a:1–2. Rabbi Elazar’s, who says an unmarried man who has relations with an unmarried woman not for marriage makes her a zona, so her hire is forbidden. The first flag is that both are unmarried; the second that it was not for marriage. Rabbi Elazar of the baraita is taken to be the Tanna Rabbi Elazar ben Shammua. The widow had to be mentioned, lest one think her hire is permitted; she too is an unmarried partner, so the rule reaches her. -/
namespace Talmud.HireOfAWidowAndRabbiElazar
open Catalog

def paragraph1 : List String := ["רבי", "אלעזר", "היא", "דאמר", "פנוי", "הבא", "על", "הפנויה", "שלא", "לשום", "אישות", "עשאה", "זונה", "אי", "ר'", "אלעזר", "מאי", "איריא", "אלמנה", "ניתני", "פנויה"]
def paragraph2 : List String := ["אלמנה", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "ובנין", "אב", "הוא", "לא", "ניתסרו", "קא", "משמע", "לן"]

def words : List String := paragraph1 ++ paragraph2
abbrev hireForbidden (unmarriedPartner notForMarriage : Bool) := unmarriedPartner && notForMarriage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 4).take 9 = ["פנוי", "הבא", "על", "הפנויה", "שלא", "לשום", "אישות", "עשאה", "זונה"]) ∧
    (hireForbidden true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 21).take 2 = ["אלמנה", "איצטריך"]) ∧
    (hireForbidden u true = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.HireOfAWidowAndRabbiElazar

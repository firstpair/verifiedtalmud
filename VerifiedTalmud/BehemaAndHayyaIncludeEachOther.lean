import VerifiedTalmud.Catalog
/-! 71a:1–2. The flags mark whether each animal is kosher. A non-kosher behema is included in non-kosher ḥayya and a kosher one in kosher ḥayya: inclusion keeps the kosher status. “These are the behema you may eat” lists the hart, the gazelle and the roebuck, which are ḥayyot: three named, so the inclusion holds. -/
namespace Talmud.BehemaAndHayyaIncludeEachOther
open Catalog

def paragraph1 : List String := ["בהמה", "טמאה", "בכלל", "חיה", "טמאה", "בהמה", "טהורה", "בכלל", "חיה", "טהורה", "ובלשון", "הזה", "אמר", "לי", "חבל", "על", "בן", "עזאי", "שלא", "שימש", "את", "רבי", "ישמעאל"]
def paragraph2 : List String := ["חיה", "בכלל", "בהמה", "מנלן", "דכתיב", "(דברים", "יד,", "ד)", "זאת", "הבהמה", "אשר", "תאכלו", "שור", "שה", "כשבים", "וגו'", "איל", "וצבי", "ויחמור", "וגו'", "הא", "כיצד", "חיה", "בכלל", "בהמה"]

def words : List String := paragraph1 ++ paragraph2
abbrev includes (kosherA kosherB : Bool) : Bool := kosherA == kosherB
abbrev hayyaAmongBehemot (named : Nat) : Bool := decide (0 < named)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 16).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["בהמה", "טמאה", "בכלל", "חיה", "טמאה"]) ∧
    (includes a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 39).take 3 = ["איל", "וצבי", "ויחמור"]) ∧
    (hayyaAmongBehemot 3 = true ∧ hayyaAmongBehemot 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BehemaAndHayyaIncludeEachOther

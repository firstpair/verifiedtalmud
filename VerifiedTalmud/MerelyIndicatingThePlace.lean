import VerifiedTalmud.Catalog
/-! 165a:6–9. She is betrothed: the instruction indicated a place, not a condition. Plain ר"ש in the mishna (Kiddushin 48a) is taken as Rabbi Shimon bar Yoḥai, and the רשב"ג of the mishna here as Rabban Shimon ben Gamliel II. The first tanna treats her instruction as strict, Rabbi Elazar as only indicating a place; Rabbi Elazar of the mishna (Gittin 65a) is taken as Rabbi Elazar ben Shamua. -/
namespace Talmud.MerelyIndicatingThePlace
open Catalog

def paragraph6 : List String := ["אמר", "אביי", "רשב\"ג", "ור\"ש", "ור'", "אלעזר", "כולהו", "סבירא", "להו", "מראה", "מקום", "הוא", "לו"]
def paragraph7 : List String := ["רשב\"ג", "הא", "דאמרן", "ר\"ש", "דתנן"]
def paragraph8 : List String := ["ר\"ש", "אומר", "אם", "הטעה", "לשבח", "הרי", "זו", "מקודשת"]
def paragraph9 : List String := ["ר'", "אלעזר", "דתנן", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "ממקום", "פלוני", "וקיבלו", "לה", "ממקום", "אחר", "פסול", "ור'", "אלעזר", "מכשיר", "מר", "סבר", "קפידא", "ומר", "סבר", "מראה", "מקום", "הוא", "לו:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev validDespiteChange (sage : Person) (changed : Bool) : Bool := !changed || decide (sage = «shimon-bar-yochai») || decide (sage = «rabbi-elazar-b-shamua») || decide (sage = «rabban-shimon-b-gamliel-(ii)»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 1 = ["רשב\"ג"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 1 = ["ר\"ש"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 5).take 2 = ["אלעזר", "כולהו"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 20).take 6 = ["אם", "הטעה", "לשבח", "הרי", "זו", "מקודשת"]) ∧
    (validDespiteChange «shimon-bar-yochai» true = true ∧ validDespiteChange «rabban-shimon-b-gamliel-(ii)» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 44).take 9 = ["מר", "סבר", "קפידא", "ומר", "סבר", "מראה", "מקום", "הוא", "לו:"]) ∧
    (validDespiteChange «rabbi-elazar-b-shamua» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MerelyIndicatingThePlace

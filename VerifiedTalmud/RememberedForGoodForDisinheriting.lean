import VerifiedTalmud.Catalog
/-! 133b:4–5. The first flag marks that his sons behave properly, the second Rabban Shimon ben Gamliel’s view (רשב"ג in a mishna, taken as Rabban Shimon ben Gamliel II). On his view the man is praised only if his sons misbehave. No: in 133b:5 the Gemara asks whether the Rabbis disagree with Rabban Shimon ben Gamliel. On the Rabbis’ view as the mishna states it, the Sages are displeased even then. -/
namespace Talmud.RememberedForGoodForDisinheriting
open Catalog

def paragraph4 : List String := ["מתני׳", "הכותב", "את", "נכסיו", "לאחרים", "והניח", "את", "בניו", "מה", "שעשה", "עשוי", "אלא", "אין", "רוח", "חכמים", "נוחה", "הימנו", "רשב\"ג", "אומר", "אם", "לא", "היו", "בניו", "נוהגים", "כשורה", "זכור", "לטוב:"]
def paragraph5 : List String := ["גמ׳", "איבעיא", "להו", "מי", "פליגי", "רבנן", "עליה", "דרשב\"ג", "או", "לא"]

def words : List String := paragraph4 ++ paragraph5
abbrev approved (sonsProper rsbg : Bool) : Bool := rsbg && !sonsProper

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 17).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 6 = ["אם", "לא", "היו", "בניו", "נוהגים", "כשורה"]) ∧
    (approved s r = true ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 6 = ["איבעיא", "להו", "מי", "פליגי", "רבנן", "עליה"]) ∧
    (approved false false = false ∧ approved false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RememberedForGoodForDisinheriting

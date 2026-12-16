import VerifiedTalmud.Catalog
/-! 80b:18–19. In Rav Yosef’s proposed reading, with other requirements met, exemption from the second Pesaḥ then depends on purity at the service. The challenge continues on 81a. If the later discharge affects purity prospectively, the first offering counts without appeasement, even though she cannot eat it. -/
namespace Talmud.ExemptionWithoutAppeasement
open Catalog

def paragraph18 : List String := ["אמר", "רב", "יוסף", "לא", "לעולם", "בבעלים", "ובפסח", "ולמעוטי", "טומאת", "התהום", "דזיבה"]
def paragraph19 : List String := ["וטומאת", "תהום", "דזיבה", "לא", "מרצה", "והתניא", "רבי", "יוסי", "אומר", "שומרת", "יום", "כנגד", "יום", "ששחטו", "וזרקו", "עליה"]

def words : List String := paragraph18 ++ paragraph19
abbrev exempt239 (pureAtService appeased : Bool) := pureAtService || appeased

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 11 = ["אמר", "רב", "יוסף", "לא", "לעולם", "בבעלים", "ובפסח", "ולמעוטי", "טומאת", "התהום", "דזיבה"]) ∧
    (exempt239 p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 9 = ["וטומאת", "תהום", "דזיבה", "לא", "מרצה", "והתניא", "רבי", "יוסי", "אומר"] ∧
     (words.drop 24).take 3 = ["ששחטו", "וזרקו", "עליה"]) ∧
    (exempt239 true false = true ∧ exempt239 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptionWithoutAppeasement

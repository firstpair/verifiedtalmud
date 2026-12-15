import VerifiedTalmud.Catalog
/-! 8a:1–2. The first flag is Rabbi’s view, the second that he said “naziriteships”. The first tanna has him shave every thirty days whatever the wording. Rabbi Yehuda HaNasi: only one who said “naziriteships like the hair of my head”; one who said “a nazirite” keeps one long term. -/
namespace Talmud.NaziriteLikeTheHairOfMyHead
open Catalog

def paragraph1 : List String := ["מתני׳", "הריני", "נזיר", "כשער", "ראשי", "וכעפר", "הארץ", "וכחול", "הים", "הרי", "זה", "נזיר", "עולם", "ומגלח", "אחת", "לשלשים", "יום"]
def paragraph2 : List String := ["רבי", "אומר", "אין", "זה", "מגלח", "אחת", "לשלשים", "יום", "ואיזהו", "מגלח", "אחת", "לשלשים", "האומר", "הרי", "עלי", "נזירות", "כשער", "ראשי", "וכעפר", "הארץ", "וכחול", "הים"]

def words : List String := paragraph1 ++ paragraph2
abbrev shaves30 (rabbiView saidNaziriteships : Bool) : Bool := !rabbiView || saidNaziriteships
abbrev isRabbi (p : Person) : Bool := decide (p = «rabi»)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 17).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 8 = ["הרי", "זה", "נזיר", "עולם", "ומגלח", "אחת", "לשלשים", "יום"]) ∧
    (shaves30 false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 29).take 6 = ["האומר", "הרי", "עלי", "נזירות", "כשער", "ראשי"]) ∧
    (shaves30 (isRabbi «rabi») false = false ∧ shaves30 (isRabbi «rabi») true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteLikeTheHairOfMyHead

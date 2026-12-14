import VerifiedTalmud.Catalog
/-! 16a:1–2. Only as a complete bundle; dismantled parts do not. The first flag is the Sages’ view, the second that the bed is dismantled. The long side with two legs and the short side with two legs, as Rabbi Ḥanan reports from Rabbi, can be leaned on a wall and sat upon, so each part is still a vessel. Rabbi Ḥanan is left unnamed. -/
namespace Talmud.BedDismantledIntoParts
open Catalog

def paragraph1 : List String := ["מטה", "מטמאת", "חבילה", "ומטהרת", "חבילה", "דברי", "ר'", "אליעזר", "וחכמים", "אומרים", "מטמאת", "אברים", "ומטהרת", "אברים", "מאי", "ניהו", "א\"ר", "חנן", "אמר", "רבי", "ארוכה", "ושתי", "כרעים", "קצרה", "ושתי", "כרעים"]
def paragraph2 : List String := ["למאי", "חזיא", "למסמכינהו", "אגודא", "ולמיתב", "עלייהו", "ומשדא", "אשלי"]

def words : List String := paragraph1 ++ paragraph2
abbrev susceptible (sagesView dismantled : Bool) : Bool := !dismantled || sagesView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 3 = ["אליעזר", "וחכמים", "אומרים"]) else
  if p = «rabi» then decide ((words.drop 18).take 3 = ["אמר", "רבי", "ארוכה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 1).take 4 = ["מטמאת", "חבילה", "ומטהרת", "חבילה"]) ∧
    (susceptible false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 4 = ["למסמכינהו", "אגודא", "ולמיתב", "עלייהו"]) ∧
    (susceptible true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BedDismantledIntoParts

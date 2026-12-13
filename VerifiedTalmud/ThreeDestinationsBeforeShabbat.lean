import VerifiedTalmud.Catalog
import VerifiedTalmud.LeavingTheDoorwayBeforeNight
/-! 18b:7. Applying the Jerusalem discussion’s timing lemma to these destinations, time for the final home is sufficient for the house near the wall and for Rabbi Akiva’s doorway whenever the times are ordered. Assuming the house by the wall is reached no later than the final home, departure alone qualifies exactly from the doorway time until just short of the wall. -/
namespace Talmud.ThreeDestinationsBeforeShabbat
open Catalog

def words : List String := ["ב\"ש", "אומרים", "אין", "מוכרין:", "ת\"ר", "ב\"ש", "אומרים", "לא", "ימכור", "אדם", "חפצו", "לנכרי", "ולא", "ישאילנו", "ולא", "ילונו", "ולא", "יתן", "לו", "במתנה", "אלא", "כדי", "שיגיע", "לביתו", "וב\"ה", "אומרים", "כדי", "שיגיע", "לבית", "הסמוך", "לחומה", "רבי", "עקיבא", "אומר", "כדי", "שיצא", "מפתח", "ביתו", "א\"ר", "יוסי", "בר'", "יהודה", "הן", "הן", "דברי", "רבי", "עקיבא", "הן", "הן", "דברי", "בית", "הלל", "לא", "בא", "רבי", "עקיבא", "אלא", "לפרש", "דברי", "ב\"ה:"]

def reaches := LeavingTheDoorwayBeforeNight.enough

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 31).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (d w h n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 4 = ["אלא", "כדי", "שיגיע", "לביתו"] ∧
     (words.drop 26).take 5 = ["כדי", "שיגיע", "לבית", "הסמוך", "לחומה"] ∧
     (words.drop 31).take 7 = ["רבי", "עקיבא", "אומר", "כדי", "שיצא", "מפתח", "ביתו"]) ∧
    (d ≤ w → w ≤ h → reaches n h → reaches n w ∧ reaches n d) := by
  refine ⟨by decide, ?_⟩
  exact (LeavingTheDoorwayBeforeNight.textualCase d w h n).2

theorem consequence (w h n d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 5 = ["כדי", "שיגיע", "לבית", "הסמוך", "לחומה"] ∧
     (words.drop 34).take 4 = ["כדי", "שיצא", "מפתח", "ביתו"]) ∧
    (w ≤ h → ((reaches n d ∧ ¬ reaches n w ∧ ¬ reaches n h) ↔ d ≤ n ∧ n < w)) := by
  refine ⟨by decide, ?_⟩
  unfold reaches LeavingTheDoorwayBeforeNight.enough
  omega

end Talmud.ThreeDestinationsBeforeShabbat

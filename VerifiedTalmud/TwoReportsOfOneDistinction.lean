import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 104a:6. Use Yoḥanan’s report about Menaḥem and the message sent by Shmuel bar Idi about his brother Ḥananya. The count is attributed to the two people whose practice is reported. Leave the messengers’ own counts open. Compare a proposed count with the popular three. Under natural subtraction, a shortfall of two recovers the proposed count of one uniquely. The closing line rejects that view. -/
namespace Talmud.TwoReportsOfOneDistinction
open Catalog

def words : List String := ["תנאי", "היא", "דא\"ר", "יוחנן", "בנן", "של", "קדושים", "אומר", "אחת", "ונהגו", "העם", "לומר", "שלש", "מאן", "ניהו", "בנן", "של", "קדושים", "רבי", "מנחם", "בר", "סימאי", "ואמאי", "קרו", "ליה", "בנן", "של", "קדושים", "דלא", "איסתכל", "בצורתא", "דזוזא", "שלח", "ליה", "רב", "שמואל", "בר", "אידי", "חנניא", "אחי", "אומר", "אחת", "ולית", "הלכתא", "כוותיה"]


def recorded (p : Person) :=
  if p = «rabbi-menachem-b-simai» || p = «hananya-brother-of-rav-shmuel-bar-idi» then some 1 else none
def difference (n : Nat) := 3 - n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-menachem-b-simai» then decide ((words.drop 18).take 4 = ["רבי", "מנחם", "בר", "סימאי"]) else
  if p = «rav-shmuel-b-idi» then decide ((words.drop 34).take 4 = ["רב", "שמואל", "בר", "אידי"]) else
  if p = «hananya-brother-of-rav-shmuel-bar-idi» then decide ((words.drop 38).take 2 = ["חנניא", "אחי"]) else
  false

theorem brotherAndAddressee :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-menachem-b-simai» = true ∧
     inPassage «rav-shmuel-b-idi» = true ∧
     inPassage «hananya-brother-of-rav-shmuel-bar-idi» = true ∧
     (words.drop 3).take 6 = ["יוחנן", "בנן", "של", "קדושים", "אומר", "אחת"] ∧
     (words.drop 13).take 9 = ["מאן", "ניהו", "בנן", "של", "קדושים", "רבי", "מנחם", "בר", "סימאי"] ∧
     (words.drop 32).take 10 = ["שלח", "ליה", "רב", "שמואל", "בר", "אידי", "חנניא", "אחי", "אומר", "אחת"]) ∧
    (recorded «rabbi-menachem-b-simai» = recorded «hananya-brother-of-rav-shmuel-bar-idi» ∧ recorded «hananya-brother-of-rav-shmuel-bar-idi» = some 1 ∧ recorded «rabbi-yochanan-b-napacha» = none ∧ recorded «rav-shmuel-b-idi» = none ∧ «hananya-brother-of-rav-shmuel-bar-idi» ≠ «rabbi-menachem-b-simai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem popularPractice (n : Nat) :
    (inPassage «rabbi-menachem-b-simai» = true ∧
     inPassage «hananya-brother-of-rav-shmuel-bar-idi» = true ∧
     (words.drop 7).take 6 = ["אומר", "אחת", "ונהגו", "העם", "לומר", "שלש"] ∧
     (words.drop 38).take 7 = ["חנניא", "אחי", "אומר", "אחת", "ולית", "הלכתא", "כוותיה"]) ∧
    (difference n = 2 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold difference
  omega

end Talmud.TwoReportsOfOneDistinction

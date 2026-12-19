import VerifiedTalmud.Catalog
/-! 10b:12–13. Rabba bar bar Ḥana reports Rabbi Yoḥanan’s identification of the leather seat cover. Take two equal edges with a qualifying central opening. The opening contributes to the handbreadth measurement. In half-finger counts, Rav Dimi gives four on each side and four in the gap. Ravin gives three, three and two. Compare total spans only, leaving the acceptable gap ratio open. -/
namespace Talmud.CountingTheOpeningInTheLeather
open Catalog

def paragraph12 : List String := ["תנן", "התם", "עור", "העסלא", "וחלל", "שלו", "מצטרפין", "בטפח"]
def paragraph13 : List String := ["מאי", "עור", "העסלא", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "עור", "כיסוי", "של", "בית", "הכסא"]

def words : List String := paragraph12 ++ paragraph13
def context10bp13 : List String := ["מאי", "עור", "העסלא", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "עור", "כיסוי", "של", "בית", "הכסא"]
def context10bp14 : List String := ["וכמה", "כי", "אתא", "רב", "דימי", "אמר", "אצבעיים", "מכאן", "ואצבעיים", "מכאן", "ואצבעיים", "ריוח", "באמצע", "כי", "אתא", "רבין", "אמר", "אצבע", "ומחצה", "מכאן", "ואצבע", "ומחצה", "מכאן", "ואצבע", "ריוח", "באמצע"]
def span (edge gap : Nat) := edge + gap + edge
def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((context10bp13.drop 4).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context10bp13.drop 8).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-dimi» then decide ((context10bp14.drop 3).take 2 = ["רב", "דימי"]) else
  if p = «ravin» then decide ((context10bp14.drop 15).take 1 = ["רבין"]) else
  false

theorem textualCase (e g hand : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["עור", "העסלא", "וחלל", "שלו", "מצטרפין", "בטפח"] ∧
     (words.drop 18).take 5 = ["עור", "כיסוי", "של", "בית", "הכסא"]) ∧
    ((span e 0 < hand ∧ hand ≤ span e g) ↔ 2*e < hand ∧ hand - 2*e ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold span
  omega

theorem consequence (small large : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 4).take 4 = ["וחלל", "שלו", "מצטרפין", "בטפח"]) ∧
    (((context10bp14.drop 6).take 7 = ["אצבעיים", "מכאן", "ואצבעיים", "מכאן", "ואצבעיים", "ריוח", "באמצע"] ∧ (context10bp14.drop 17).take 9 = ["אצבע", "ומחצה", "מכאן", "ואצבע", "ומחצה", "מכאן", "ואצבע", "ריוח", "באמצע"]) ∧ (span (4*small) (4*small) = span (3*large) (2*large) ↔ 3*small = 2*large)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold span
  omega

end Talmud.CountingTheOpeningInTheLeather

import VerifiedTalmud.Catalog
/-! 98a:11. Rabba exempts the person who burned the note from the debt represented by it. Isolate the material component in an additive comparison without deciding the actual award for the paper. Rami bar Ḥama’s dilemma separates the ability to rewrite the note from knowledge of its value. Rava’s answer allows crediting the account in the absence of witnesses. -/
namespace Talmud.TheDocumentAndProofOfItsValue
open Catalog

def words : List String := ["ואמר", "רבה", "השורף", "שטרו", "של", "חבירו", "פטור", "דאמר", "ליה", "ניירא", "קלאי", "מינך", "מתקיף", "לה", "רמי", "בר", "חמא", "היכי", "דמי"]
def context98bp1 : List String := ["אי", "דאיכא", "סהדי", "דידעי", "מאי", "הוה", "בשטרא", "ליכתבו", "ליה", "שטרא", "מעליא", "ואי", "דליכא", "סהדי", "אנן", "מנא", "ידעינן", "אמר", "רבא", "תהא", "במאמינו"]


def directLoss (paper _debt : Nat) := paper
def knownLostEvidence (witnesses acceptedAccount : Bool) :=
  !witnesses && (witnesses || acceptedAccount)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["ואמר", "רבה"]) else
  if p = «rami-b-hama» then decide ((words.drop 12).take 5 = ["מתקיף", "לה", "רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((context98bp1.drop 17).take 2 = ["אמר", "רבא"]) else
  false

theorem paper (paper first second : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 5 = ["השורף", "שטרו", "של", "חבירו", "פטור"] ∧
     (words.drop 9).take 3 = ["ניירא", "קלאי", "מינך"]) ∧
    (directLoss paper first = directLoss paper second ∧ paper + first - directLoss paper first = first) := by
  refine ⟨by decide, ?_⟩
  unfold directLoss
  omega

theorem evidence (witnesses accepted : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (context98bp1.drop 0).take 7 = ["אי", "דאיכא", "סהדי", "דידעי", "מאי", "הוה", "בשטרא"] ∧
     (words.drop 12).take 7 = ["מתקיף", "לה", "רמי", "בר", "חמא", "היכי", "דמי"]) ∧
    (knownLostEvidence witnesses accepted = true ↔ witnesses = false ∧ accepted = true) := by
  refine ⟨by decide, ?_⟩
  cases witnesses <;> cases accepted <;> decide

end Talmud.TheDocumentAndProofOfItsValue

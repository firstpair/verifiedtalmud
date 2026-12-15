import VerifiedTalmud.Catalog
/-! 29a:17–18. In a court of three the majority decides; the greatest judge announces that verdict in the court’s name. Two judges for liability make the verdict liable, one does not. He may not say “my colleagues outnumbered me”, for that is talebearing. The colleagues c who outvoted him, with him making up the court of three, are a majority. -/
namespace Talmud.TheGreatestJudgeAnnouncesTheMajority
open Catalog

def paragraph17 : List String := ["גמרו", "את", "הדבר", "היו", "מכניסין", "אותן", "הגדול", "שבדיינין", "אומר", "איש", "פלוני", "אתה", "זכאי", "איש", "פלוני", "אתה", "חייב"]
def paragraph18 : List String := ["ומניין", "לכשיצא", "לא", "יאמר", "אני", "מזכה", "וחביריי", "מחייבים", "אבל", "מה", "אעשה", "שחביריי", "רבו", "עלי", "על", "זה", "נאמר", "((ויקרא", "יט,", "טז)", "לא", "תלך", "רכיל", "בעמך", "ואומר)", "(משלי", "יא,", "יג)", "הולך", "רכיל", "מגלה", "סוד:"]

def words : List String := paragraph17 ++ paragraph18
abbrev judges : Nat := 3
abbrev liableVerdict (forLiability : Nat) : Bool := decide (2 * forLiability > judges)

theorem textualCase  :
    ((words.drop 6).take 11 = ["הגדול", "שבדיינין", "אומר", "איש", "פלוני", "אתה", "זכאי", "איש", "פלוני", "אתה", "חייב"]) ∧
    (liableVerdict 2 = true ∧ liableVerdict 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    ((words.drop 28).take 3 = ["שחביריי", "רבו", "עלי"]) ∧
    (c + 1 = judges → 2 * c > judges) := by
  refine ⟨by decide, ?_⟩
  unfold judges
  omega

end Talmud.TheGreatestJudgeAnnouncesTheMajority

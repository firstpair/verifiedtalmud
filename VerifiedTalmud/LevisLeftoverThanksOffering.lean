import VerifiedTalmud.Catalog
/-! 80b:13–14. A thanks offering is eaten for a day and a night, a peace offering for two days and a night. Eaten as a thanks offering, the peace offering would lose its time, so Rabbi rejects the proposal; the model counts days. The flags mark a proper thanks offering and the leftover of a thanks offering, which needs no loaves. Levi would bring an animal with loaves to serve as either; Rabbi says he has no brain in his skull. Levi is taken to be Levi ben Sisi, Rabbi’s student. -/
namespace Talmud.LevisLeftoverThanksOffering
open Catalog

def paragraph13 : List String := ["וליתי", "בהמה", "ולחם", "ולימא", "אי", "הך", "דקיימא", "תמורה", "היא", "הא", "תודה", "והא", "לחמה", "אי", "הך", "דקיימא", "תודה", "היא", "הא", "לחמה", "והא", "תיהוי", "שלמים", "אמר", "להו", "משום", "דקא", "ממעט", "באכילה", "דשלמים"]
def paragraph14 : List String := ["אמר", "לוי", "לרבי", "וליתי", "בהמה", "ולחם", "ולימא", "אי", "הך", "דקיימא", "תמורה", "היא", "הא", "תודה", "והא", "לחמה", "ואי", "האי", "דקיימא", "תודה", "היא", "הא", "לחמה", "והא", "תיהוי", "מותר", "דתודה", "אמר", "ליה", "כמדומה", "אני", "שאין", "לו", "מוח", "בקדקדו"]

def words : List String := paragraph13 ++ paragraph14
abbrev eatingDays (thanks : Bool) : Nat := if thanks then 1 else 2
abbrev needsLoaves (thanksProper leftover : Bool) := thanksProper && !leftover

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 31).take 1 = ["לוי"]) else
  if p = «rabi» then decide ((words.drop 32).take 1 = ["לרבי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 25).take 5 = ["משום", "דקא", "ממעט", "באכילה", "דשלמים"]) ∧
    (eatingDays true + n < eatingDays false + n) := by
  refine ⟨by decide, ?_⟩
  show 1 + n < 2 + n
  omega

theorem consequence (t : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 53).take 4 = ["והא", "תיהוי", "מותר", "דתודה"]) ∧
    (needsLoaves true false = true ∧ needsLoaves t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LevisLeftoverThanksOffering

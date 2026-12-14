import VerifiedTalmud.Catalog
/-! 80a:13–14. He brings other loaves, provided the offering itself remains. The first flag says the loaves were lost, the second that the offering was lost. He brings no other thanks offering: the loaves come on account of the offering, not the offering on account of the loaves. -/
namespace Talmud.LoavesFollowTheThanksOffering
open Catalog

def paragraph13 : List String := ["אמר", "ר'", "אבא", "זו", "תודה", "וזו", "לחמה", "אבד", "הלחם", "מביא", "לחם", "אחר", "אבדה", "תודה", "אינו", "מביא", "תודה", "אחרת", "מאי", "טעמא", "לחם", "לגלל", "תודה", "ואין", "תודה", "לגלל", "לחם"]
def paragraph14 : List String := ["ואמר", "רבא", "הפריש", "מעות", "לתודתו"]

def words : List String := paragraph13 ++ paragraph14
abbrev mustReplace (lostLoaves lostOffering : Bool) : Bool := lostLoaves && !lostOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "אבא"]) else
  if p = «rava» then decide ((words.drop 27).take 3 = ["ואמר", "רבא", "הפריש"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["אבד", "הלחם", "מביא", "לחם", "אחר"]) ∧
    (mustReplace true false = true ∧ mustReplace false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 7 = ["לחם", "לגלל", "תודה", "ואין", "תודה", "לגלל", "לחם"]) ∧
    (mustReplace l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LoavesFollowTheThanksOffering

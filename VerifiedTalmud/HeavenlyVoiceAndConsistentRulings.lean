import VerifiedTalmud.Catalog
/-! 7a:1–2. The first flag marks Rabbi Yehoshua’s view, the second a Divine Voice that rules. The flags mark following authority A on each of two related questions. Taking the leniencies of both, or the stringencies of both, is excluded; one follows one authority in both. -/
namespace Talmud.HeavenlyVoiceAndConsistentRulings
open Catalog

def paragraph1 : List String := ["ורבי", "יהושע", "היא", "דלא", "משגח", "בבת", "קול"]
def paragraph2 : List String := ["ואיבעית", "אימא", "הכי", "קאמר", "כל", "היכא", "דמשכחת", "תרי", "תנאי", "ותרי", "אמוראי", "דפליגי", "אהדדי", "כעין", "מחלוקת", "ב\"ש", "וב\"ה", "לא", "ליעבד", "כי", "קוליה", "דמר", "וכי", "קוליה", "דמר", "ולא", "כחומריה", "דמר", "וכי", "חומריה", "דמר", "אלא", "או", "כי", "קוליה", "דמר", "וכחומריה", "עביד", "או", "כקוליה", "דמר", "וכחומריה", "עביד"]

def words : List String := paragraph1 ++ paragraph2
abbrev followsVoice (yehoshua voice : Bool) : Bool := voice && !yehoshua
abbrev consistent (firstFromA secondFromA : Bool) : Bool := firstFromA == secondFromA

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 3 = ["ורבי", "יהושע", "היא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 4 = ["דלא", "משגח", "בבת", "קול"]) ∧
    (followsVoice y true = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 24).take 8 = ["לא", "ליעבד", "כי", "קוליה", "דמר", "וכי", "קוליה", "דמר"]) ∧
    (consistent a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HeavenlyVoiceAndConsistentRulings

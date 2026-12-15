import VerifiedTalmud.Catalog
/-! 24b:1–3. The flags mark that the second hand is one’s own and Rabbi Yoḥanan’s view. Rabbi Yoḥanan says one’s own hand and another’s are alike, to disqualify sacrificial food but not to render it impure. Rabbi Yona reports in Rabbi Ami’s name that Reish Lakish retracted and said the same as Rabbi Yoḥanan; his first view, which excluded another’s hand, gives no effect there. -/
namespace Talmud.ReishLakishRetractsOnTheHand
open Catalog

def paragraph1 : List String := ["אבל", "יד", "חבירו", "לא", "ור'", "יוחנן", "אמר", "אחד", "ידו", "ואחד", "יד", "חבירו", "באותה", "היד", "לפסול", "אבל", "לא", "לטמא"]
def paragraph2 : List String := ["ממאי", "מדקתני", "סיפא", "שהיד", "מטמאה", "חבירתה", "לקדש", "אבל", "לא", "לתרומה", "הא", "תו", "למה", "לי", "הא", "תנא", "ליה", "רישא", "אלא", "לאו", "שמע", "מינה", "לאתויי", "יד", "חבירו"]
def paragraph3 : List String := ["ואף", "ר\"ל", "הדר", "ביה", "דא\"ר", "יונה", "א\"ר", "אמי", "אמר", "ר\"ל", "אחד", "ידו", "ואחד", "יד", "חבירו", "באותה", "היד", "לפסול", "אבל", "לא", "לטמא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev handDisqualifies (ownHand rYohanansView : Bool) : Bool := ownHand || rYohanansView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["ור'", "יוחנן", "אמר"]) else
  if p = «rabbi-yonah» then decide ((words.drop 47).take 2 = ["דא\"ר", "יונה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 49).take 2 = ["א\"ר", "אמי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 51).take 3 = ["אמר", "ר\"ל", "אחד"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 8 = ["ור'", "יוחנן", "אמר", "אחד", "ידו", "ואחד", "יד", "חבירו"]) ∧
    (handDisqualifies true v = true ∧ handDisqualifies false true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 43).take 4 = ["ואף", "ר\"ל", "הדר", "ביה"]) ∧
    (handDisqualifies false true = true ∧ handDisqualifies false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReishLakishRetractsOnTheHand

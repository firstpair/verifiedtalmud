import VerifiedTalmud.Catalog
/-! 137a:4. Number the due day 0 for Shabbat eve, 1 for Shabbat and 2 for after Shabbat. Each function states liability for circumcising that baby on Shabbat by mistake. Rabbi Eliezer and Rabbi Yehoshua dispute the next case at 137a:5. Rabbi Yehoshua exempts a late circumcision because it fulfills a mitzva. They agree on the baby due after Shabbat. -/
namespace Talmud.TwoBabiesAndTheDayAfterShabbat
open Catalog

def words : List String := ["מתני׳", "מי", "שהיו", "לו", "שני", "תינוקות", "אחד", "למול", "אחר", "השבת", "ואחד", "למול", "בשבת", "ושכח", "ומל", "את", "של", "אחר", "השבת", "בשבת", "חייב"]

def context137ap5 : List String := ["אחד", "למול", "בע\"ש", "ואחד", "למול", "בשבת", "ושכח", "ומל", "את", "של", "ע\"ש", "בשבת", "רבי", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר:"]
abbrev eliezer2164 (due : Nat) : Prop := due ≠ 1
abbrev yehoshua2164 (due : Nat) : Prop := due = 2
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context137ap5.drop 12).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context137ap5.drop 16).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 15 = ["אחד", "למול", "אחר", "השבת", "ואחד", "למול", "בשבת", "ושכח", "ומל", "את", "של", "אחר", "השבת", "בשבת", "חייב"]) ∧
    (eliezer2164 2 ∧ yehoshua2164 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 13).take 8 = ["ושכח", "ומל", "את", "של", "אחר", "השבת", "בשבת", "חייב"]) ∧
    (d ≤ 2 → ((eliezer2164 d ∧ ¬ yehoshua2164 d) ↔ d = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold eliezer2164 yehoshua2164
  omega

end Talmud.TwoBabiesAndTheDayAfterShabbat

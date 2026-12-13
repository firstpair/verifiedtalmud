import VerifiedTalmud.Catalog
/-! 20a:10. The group including Rabbi Ḥiyya bar Abba and Rabbi Ammi reasons from a seven-day festival. Given equal durations, knowing the festival length fixes the mourning period. The analogy by itself transfers duration. A one-day example and a seven-day example cannot both determine the same mourning period by that rule. -/
namespace Talmud.TheFestivalComparisonForMourning
open Catalog

def words : List String := ["יתיב", "רבי", "חייא", "בר", "אבא", "ורבי", "אמי", "ור'", "יצחק", "נפחא", "אקילעא", "דרבי", "יצחק", "בן", "אלעזר", "נפק", "מילתא", "מבינייהו", "מנין", "לאבילות", "שבעה", "דכתיב", "(עמוס", "ח,", "י)", "והפכתי", "חגיכם", "לאבל", "מה", "חג", "שבעה", "אף", "אבילות", "שבעה"]

def analogy (festival mourning : Nat) := mourning = festival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 5).take 2 = ["ורבי", "אמי"]) else
  false

theorem textualCase (f m : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 3 = ["מנין", "לאבילות", "שבעה"] ∧
     (words.drop 25).take 9 = ["והפכתי", "חגיכם", "לאבל", "מה", "חג", "שבעה", "אף", "אבילות", "שבעה"]) ∧
    (analogy f m → f = 7 → m = 7) := by
  refine ⟨by decide, ?_⟩
  unfold analogy
  omega

theorem consequence (f g m : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 28).take 6 = ["מה", "חג", "שבעה", "אף", "אבילות", "שבעה"]) ∧
    (f ≠ g → analogy f m → ¬ analogy g m) := by
  refine ⟨by decide, ?_⟩
  unfold analogy
  omega

end Talmud.TheFestivalComparisonForMourning

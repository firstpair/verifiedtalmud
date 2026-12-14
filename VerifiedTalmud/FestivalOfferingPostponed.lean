import VerifiedTalmud.Catalog
/-! 5a:18–19. Let s be the Shabbat and d the day of slaughter in a count of days. Rav Ashi cites this as postponement even for a one-day festival. Record the stated chain. The report itself concerns Rabbi Yehuda HaNasi. -/
namespace Talmud.FestivalOfferingPostponed
open Catalog

def paragraph18 : List String := ["רב", "אשי", "אמר", "חגיגה", "וכל", "זמן", "חגיגה", "מאחרין", "ואפי'", "עצרת", "דחד", "יומא", "מאחרין", "דתנן", "מודים", "שאם", "חל", "עצרת", "להיות", "בשבת", "שיום", "טבוח", "אחר", "השבת"]
def paragraph19 : List String := ["אמר", "רבי", "אלעזר", "אמר", "רבי", "חנינא", "רבי", "נטע", "נטיעה", "בפורים"]

def words : List String := paragraph18 ++ paragraph19
abbrev source (p : Person) : Option Person := if p = «rabbi-elazar-b-pedat» then some «rabbi-chanina-b-chama» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 26).take 1 = ["אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 29).take 1 = ["חנינא"]) else
  if p = «rabi» then decide ((words.drop 30).take 2 = ["רבי", "נטע"]) else
  false

theorem textualCase (s d : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 20).take 4 = ["שיום", "טבוח", "אחר", "השבת"]) ∧
    (d = s + 1 → s < d ∧ d - s = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 24).take 10 = ["אמר", "רבי", "אלעזר", "אמר", "רבי", "חנינא", "רבי", "נטע", "נטיעה", "בפורים"]) ∧
    (source «rabbi-elazar-b-pedat» = some «rabbi-chanina-b-chama» ∧ source «rabbi-chanina-b-chama» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalOfferingPostponed

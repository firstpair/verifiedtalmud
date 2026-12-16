import VerifiedTalmud.Catalog
/-! 35b:19–21. The corrected reading compares sacrificial portions throughout. Offering these outside incurs liability in the mother’s case alone among the two cases. The new mishna addresses plans to leave blood or portions until tomorrow or take them outside. Only Rabbi Yehuda disqualifies on those grounds. -/
namespace Talmud.MatchingTheSacrificialPortions
open Catalog

def paragraph19 : List String := ["אימא", "המעלה", "מהן", "בחוץ", "פטור", "הא", "מאימורי", "אימן", "חייב"]
def paragraph20 : List String := ["והא", "מהן", "קתני", "ואימן", "דומיא", "דידהו", "אלא", "אימא", "המעלה", "מאימוריהן", "בחוץ", "פטור", "הא", "מאימורי", "אימן", "חייב:"]
def paragraph21 : List String := ["מתני׳", "שחטו", "על", "מנת", "להניח", "את", "דמו", "או", "אימוריו", "למחר", "או", "להוציאן", "לחוץ", "רבי", "יהודה", "פוסל", "וחכמים", "מכשירין", "ע\"מ", "ליתנן", "על", "גבי", "הכבש", "שלא", "כנגד", "היסוד", "וליתן", "את", "הניתנים", "למעלן", "למטה", "ואת", "הניתנים", "למטה", "למעלן", "ואת", "הניתנים"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev outside235 (mother portions : Bool) := mother && portions
abbrev disqualify235 (yehuda delay remove : Bool) := yehuda && (delay || remove)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 38).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 4 = ["הא", "מאימורי", "אימן", "חייב"] ∧
     (words.drop 15).take 10 = ["אלא", "אימא", "המעלה", "מאימוריהן", "בחוץ", "פטור", "הא", "מאימורי", "אימן", "חייב:"]) ∧
    (outside235 true true = true ∧ outside235 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 16 = ["על", "מנת", "להניח", "את", "דמו", "או", "אימוריו", "למחר", "או", "להוציאן", "לחוץ", "רבי", "יהודה", "פוסל", "וחכמים", "מכשירין"]) ∧
    (disqualify235 true d r ≠ disqualify235 false d r ↔ d = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.MatchingTheSacrificialPortions

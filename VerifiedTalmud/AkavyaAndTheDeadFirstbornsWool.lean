import VerifiedTalmud.Catalog
/-! 26a:3. All permit it; the first flag marks slaughter, the second Akavya ben Mahalalel’s view. Akavya ben Mahalalel permits and the Sages forbid; Rabbi Yose reports his father Abba Ḥalafta. -/
namespace Talmud.AkavyaAndTheDeadFirstbornsWool
open Catalog

def words : List String := ["אמר", "רבי", "יוסי", "מודה", "אבא", "חלפתא", "בזה", "שהוא", "מותר", "אבל", "בייחוד", "אמרו", "חכמים", "יניחנו", "בחלון", "שמא", "יש", "תקוה", "שחטו", "דברי", "הכל", "מותר", "מת", "עקביא", "בן", "מהללאל", "מתיר", "וחכמים", "אוסרים"]

abbrev woolPermitted (slaughtered akavyaView : Bool) := slaughtered || akavyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["יוסי", "מודה"]) else
  if p = «abba-halafta» then decide ((words.drop 4).take 2 = ["אבא", "חלפתא"]) else
  if p = «akavyah-b-mahalalel» then decide ((words.drop 23).take 3 = ["עקביא", "בן", "מהללאל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-halafta» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 18).take 4 = ["שחטו", "דברי", "הכל", "מותר"]) ∧
    (woolPermitted true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-halafta» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 22).take 7 = ["מת", "עקביא", "בן", "מהללאל", "מתיר", "וחכמים", "אוסרים"]) ∧
    (woolPermitted false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AkavyaAndTheDeadFirstbornsWool

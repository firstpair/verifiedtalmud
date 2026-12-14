import VerifiedTalmud.Catalog
/-! 49a:13–15. The first flag says he enters with his own bull, the second that he has only the blood of a bull slaughtered by another priest. He must enter with the bull, not merely with its blood. Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama, the usual referent of the plain name. The flags record that the incense was scooped and that the bull had already been slaughtered. Scooping before the slaughter does nothing. -/
namespace Talmud.IncenseScoopedBeforeTheBull
open Catalog

def paragraph13 : List String := ["ומי", "אמר", "רבי", "חנינא", "הכי", "והאמר", "רבי", "חנינא", "בפר", "ולא", "בדמו", "של", "פר"]
def paragraph14 : List String := ["ואמר", "רבי", "חנינא", "קטורת", "שחפנה", "קודם", "שחיטת", "הפר", "לא", "עשה", "ולא", "כלום"]
def paragraph15 : List String := ["הכי", "קאמר", "מדקא", "מיבעיא", "ליה", "הא", "מכלל", "דקסבר", "בפר", "ואפילו", "בדמו", "של", "פר", "ולמאי", "דסבירא", "ליה", "שאילתו", "כשאילת", "הראשונים"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev entryValid (ownBull onlyBlood : Bool) := ownBull && !onlyBlood
abbrev scoopCounts (scooped bullSlaughtered : Bool) := scooped && bullSlaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 13).take 4 = ["ואמר", "רבי", "חנינא", "קטורת"]) else
  false

theorem textualCase (o b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 8).take 5 = ["בפר", "ולא", "בדמו", "של", "פר"]) ∧
    (entryValid o b = true ↔ o = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 16).take 9 = ["קטורת", "שחפנה", "קודם", "שחיטת", "הפר", "לא", "עשה", "ולא", "כלום"]) ∧
    (scoopCounts s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.IncenseScoopedBeforeTheBull

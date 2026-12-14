import VerifiedTalmud.Catalog
/-! 40b:9–10. For the good order of the world the second master is compelled to free him and the slave writes a note for his value; Rabban Shimon ben Gamliel says only the master writes a release. The first flag is the enactment; the second Rabban Shimon ben Gamliel’s view, taken to be that of the father of Rabbi Yehuda HaNasi. Rav explains that it was the first master who freed him, and by strict law the slave owes nothing to the second master; without the enactment no note is written. -/
namespace Talmud.MortgagedSlaveFreed
open Catalog

def paragraph9 : List String := ["מתני׳", "עבד", "שעשאו", "רבו", "אפותיקי", "לאחרים", "ושיחררו", "שורת", "הדין", "אין", "העבד", "חייב", "כלום", "אלא", "מפני", "תיקון", "העולם", "כופין", "את", "רבו", "ועושה", "אותו", "בן", "חורין", "וכותב", "שטר", "על", "דמיו", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אינו", "כותב", "אלא", "משחרר:"]
def paragraph10 : List String := ["גמ׳", "עבד", "שעשאו", "רבו", "אפותיקי", "ושיחררו:", "מי", "שחררו", "אמר", "רב", "רבו", "ראשון", "שורת", "הדין", "אין", "העבד", "חייב", "כלום", "לרבו", "שני"]

def words : List String := paragraph9 ++ paragraph10
abbrev writesNote (forOrder rsbgView : Bool) := forOrder && !rsbgView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 28).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  if p = «rav» then decide ((words.drop 45).take 3 = ["אמר", "רב", "רבו"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 7 = ["כופין", "את", "רבו", "ועושה", "אותו", "בן", "חורין"]) ∧
    (writesNote true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 8 = ["שורת", "הדין", "אין", "העבד", "חייב", "כלום", "לרבו", "שני"]) ∧
    (writesNote false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MortgagedSlaveFreed

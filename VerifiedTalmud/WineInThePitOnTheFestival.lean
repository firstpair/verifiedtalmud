import VerifiedTalmud.Catalog
/-! 12a:12–13. The flags mark a large loss and Rabbi Yosei’s view. Rabbi Yosei: he draws it off, finishes and seals it in the usual way; Rabbi Yehuda requires covering boards. One might think Rabbi Yosei permits only for oil, whose loss is large, and that Rabbi Yehuda concedes there; for wine, with a smaller loss, Rabbi Yehuda’s rule applies. -/
namespace Talmud.WineInThePitOnTheFestival
open Catalog

def paragraph12 : List String := ["מתני׳", "וכן", "מי", "שהיה", "יינו", "בתוך", "הבור", "ואירעו", "אבל", "או", "אונס", "או", "שהטעוהו", "זולף", "וגומר", "וגף", "כדרכו", "דברי", "ר'", "יוסי", "ר'", "יהודה", "אומר", "עושה", "לו", "לימודים", "בשביל", "שלא", "יחמיץ:"]
def paragraph13 : List String := ["גמ׳", "וצריכא", "דאי", "אשמעינן", "קמייתא", "בההיא", "קאמר", "ר'", "יוסי", "משום", "דמישחא", "נפיש", "פסידיה", "אבל", "חמרא", "דלא", "נפיש", "פסידיה", "אימא", "מודי", "ליה", "לרבי", "יהודה", "ואי", "אשמעינן", "בתרייתא", "בההיא", "קאמר", "רבי", "יהודה", "אבל", "בהך", "אימא", "מודה", "לר'", "יוסי", "צריכא"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayComplete (bigLoss yoseView : Bool) : Bool := yoseView || bigLoss

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 3 = ["דברי", "ר'", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 4 = ["זולף", "וגומר", "וגף", "כדרכו"]) ∧
    (mayComplete l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 4 = ["משום", "דמישחא", "נפיש", "פסידיה"]) ∧
    (mayComplete true false = true ∧ mayComplete false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineInThePitOnTheFestival

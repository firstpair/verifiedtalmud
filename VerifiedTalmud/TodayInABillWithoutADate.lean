import VerifiedTalmud.Catalog
/-! 172b:2–4. The first flag marks a date, the second the words “I divorced her today”. Abba Shaul validates it when “today” is written. Rabba (רבה, taken to be Rabbah bar Nachmani) found this baraita after Rav Hisda sent him, as Rav Huna would ask. The first flag marks the words “from you”, the second the man who produces the note in court. “Today” means the day the bill is produced; likewise “from you” means the man from whose hand the note comes. -/
namespace Talmud.TodayInABillWithoutADate
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רב", "חסדא", "לרבה", "פוק", "עיין", "בה", "דלאורתא", "בעי", "לה", "רב", "הונא", "מינך"]
def paragraph3 : List String := ["נפק", "דק", "ואשכח", "דתניא", "גט", "שיש", "עליו", "עדים", "ואין", "בו", "זמן", "אבא", "שאול", "אומר", "אם", "כתוב", "בו", "גרשתיה", "היום", "כשר"]
def paragraph4 : List String := ["אלמא", "היום", "ההוא", "יומא", "דנפיק", "ביה", "משמע", "הכא", "נמי", "ממך", "מההוא", "גברא", "דנפיק", "מתותי", "ידיה", "משמע"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev divorceValid (hasDate writesToday : Bool) : Bool := hasDate || writesToday
abbrev pointsToProducer (wordFromYou producedInCourt : Bool) : Bool := wordFromYou && producedInCourt

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 3 = ["רב", "חסדא", "לרבה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 2 = ["לרבה", "פוק"]) else
  if p = «rav-huna» then decide ((words.drop 9).take 4 = ["בעי", "לה", "רב", "הונא"]) else
  if p = «abba-shaul» then decide ((words.drop 25).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 28).take 6 = ["אם", "כתוב", "בו", "גרשתיה", "היום", "כשר"]) ∧
    (divorceValid false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 43).take 7 = ["ממך", "מההוא", "גברא", "דנפיק", "מתותי", "ידיה", "משמע"]) ∧
    (pointsToProducer true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TodayInABillWithoutADate

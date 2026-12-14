import VerifiedTalmud.Catalog
/-! 49b:4–7. That the raven cares for its young and this man does not. The Usha enactment is reported by Rabbi Ile’a from Reish Lakish in the name of Rabbi Yehuda bar Ḥanina, who has no catalog entry; Rav Yehuda used a like rebuke. Only a man of means is compelled, as Rava compelled Rav Natan bar Ami and took four hundred zuz from him for charity. -/
namespace Talmud.RavenAndTheWealthyFather
open Catalog

def paragraph4 : List String := ["אמר", "רבי", "אילעא", "אמר", "ריש", "לקיש", "משום", "רבי", "יהודה", "בר", "חנינא", "באושא", "התקינו", "שיהא", "אדם", "זן", "את", "בניו", "ואת", "בנותיו", "כשהן", "קטנים", "איבעיא", "להו", "הלכתא", "כוותיה", "או", "אין", "הלכתא", "כוותיה", "תא", "שמע", "כי", "הוה", "אתו", "לקמיה", "דרב", "יהודה", "אמר", "להו", "יארוד", "ילדה", "ואבני", "מתא", "שדיא"]
def paragraph5 : List String := ["כי", "הוה", "אתו", "לקמיה", "דרב", "חסדא", "אמר", "להו", "כפו", "ליה", "אסיתא", "בצבורא", "וליקום", "ולימא", "עורבא", "בעי", "בניה", "וההוא", "גברא", "לא", "בעי", "בניה", "ועורבא", "בעי", "בניה", "והכתיב", "(תהלים", "קמז,", "ט)", "לבני", "עורב", "אשר", "יקראו", "לא", "קשיא", "הא", "בחיורי", "הא", "באוכמי"]
def paragraph6 : List String := ["כי", "הוה", "אתי", "לקמיה", "דרבא", "אמר", "ליה", "ניחא", "לך", "דמיתזני", "בניך", "מצדקה"]
def paragraph7 : List String := ["ולא", "אמרן", "אלא", "דלא", "אמיד", "אבל", "אמיד", "כפינן", "ליה", "על", "כרחיה", "כי", "הא", "דרבא", "כפייה", "לרב", "נתן", "בר", "אמי", "ואפיק", "מיניה", "ד'", "מאה", "זוזי", "לצדקה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev shamed (ravenCares fatherCares : Bool) := ravenCares && !fatherCares
abbrev coerced (wealthy refuses : Bool) := wealthy && refuses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אילעא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 36).take 2 = ["דרב", "יהודה"]) else
  if p = «rav-chisda» then decide ((words.drop 49).take 2 = ["דרב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 88).take 1 = ["דרבא"]) else
  if p = «rabbi-natan-bar-ami» then decide ((words.drop 112).take 3 = ["נתן", "בר", "אמי"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-natan-bar-ami» = true ∧
     (words.drop 59).take 8 = ["עורבא", "בעי", "בניה", "וההוא", "גברא", "לא", "בעי", "בניה"]) ∧
    (shamed r f = true ↔ r = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-natan-bar-ami» = true ∧
     (words.drop 96).take 11 = ["ולא", "אמרן", "אלא", "דלא", "אמיד", "אבל", "אמיד", "כפינן", "ליה", "על", "כרחיה"] ∧
     (words.drop 118).take 3 = ["מאה", "זוזי", "לצדקה"]) ∧
    (coerced w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RavenAndTheWealthyFather

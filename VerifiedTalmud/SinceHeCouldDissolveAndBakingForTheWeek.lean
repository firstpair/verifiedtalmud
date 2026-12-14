import VerifiedTalmud.Catalog
/-! 46b:2–4. The first flag marks the principle “since”, the second that he could have the designation dissolved. Rabbi Eliezer applies “since”; Rabbi Yehoshua does not. These are the Tannaim Rabbi Eliezer ben Hyrcanus and Rabbi Yehoshua ben Ḥananya. Rav Ḥisda: he is flogged. Rabba: he is not, since guests might come and the bread would serve the Festival. The flag records that view and the baking for a weekday. -/
namespace Talmud.SinceHeCouldDissolveAndBakingForTheWeek
open Catalog

def paragraph2 : List String := ["גמ׳", "לימא", "בטובת", "הנאה", "קמיפלגי", "דר'", "אליעזר", "סבר", "טובת", "הנאה", "ממון", "ור'", "יהושע", "סבר", "טובת", "הנאה", "אינה", "ממון"]
def paragraph3 : List String := ["לא", "דכולי", "עלמא", "סברי", "טובת", "הנאה", "אינה", "ממון", "והכא", "בהואיל", "קמיפלגי", "דר'", "אליעזר", "סבר", "אמרינן", "הואיל", "ואי", "בעי", "איתשיל", "עלה", "ממוניה", "הוא", "ור'", "יהושע", "סבר", "לא", "אמרינן", "הואיל"]
def paragraph4 : List String := ["איתמר", "האופה", "מיום", "טוב", "לחול", "רב", "חסדא", "אמר", "לוקה", "רבה", "אמר", "אינו", "לוקה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev hisOwn (appliesSince couldDissolve : Bool) := appliesSince && couldDissolve
abbrev flogged (appliesSince bakedForWeekday : Bool) := bakedForWeekday && !appliesSince

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 4 = ["דר'", "אליעזר", "סבר", "טובת"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 11).take 4 = ["ור'", "יהושע", "סבר", "טובת"]) else
  if p = «rav-chisda» then decide ((words.drop 51).take 4 = ["רב", "חסדא", "אמר", "לוקה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 55).take 4 = ["רבה", "אמר", "אינו", "לוקה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 30).take 10 = ["אליעזר", "סבר", "אמרינן", "הואיל", "ואי", "בעי", "איתשיל", "עלה", "ממוניה", "הוא"]) ∧
    (hisOwn true true = true ∧ hisOwn false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 47).take 4 = ["האופה", "מיום", "טוב", "לחול"]) ∧
    (flogged false true = true ∧ flogged true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinceHeCouldDissolveAndBakingForTheWeek

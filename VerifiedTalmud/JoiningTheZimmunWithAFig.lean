import VerifiedTalmud.Catalog
/-! 48a:8–10. The first flag marks reclining with the diners, the second eating anything at all, even one dried fig. Rabban Shimon ben Gamliel is taken to be the second of that name, the tanna of the baraitot. The first flag marks eating an olive-bulk of grain, the second having joined. Rav Ḥana bar Yehuda, who reports a similar ruling from Rava, has no catalog entry. -/
namespace Talmud.JoiningTheZimmunWithAFig
open Catalog

def paragraph8 : List String := ["מיתיבי", "רשב\"ג", "אומר", "עלה", "והסיב", "עמהם", "אפילו", "לא", "טבל", "עמהם", "אלא", "בציר", "ולא", "אכל", "עמהם", "אלא", "גרוגרת", "אחת", "מצטרף"]
def paragraph9 : List String := ["אצטרופי", "מצטרף", "אבל", "להוציא", "את", "הרבים", "ידי", "חובתן", "עד", "שיאכל", "כזית", "דגן"]
def paragraph10 : List String := ["איתמר", "נמי", "אמר", "רב", "חנא", "בר", "יהודה", "משמיה", "דרבא", "אפי'", "לא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev joins (reclined ateAny : Bool) : Bool := reclined && ateAny
abbrev canExempt (oliveOfGrain joined : Bool) : Bool := joined && oliveOfGrain

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 2 = ["רשב\"ג", "אומר"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 13 = ["אפילו", "לא", "טבל", "עמהם", "אלא", "בציר", "ולא", "אכל", "עמהם", "אלא", "גרוגרת", "אחת", "מצטרף"]) ∧
    (joins true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 10 = ["אבל", "להוציא", "את", "הרבים", "ידי", "חובתן", "עד", "שיאכל", "כזית", "דגן"]) ∧
    (canExempt o true = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.JoiningTheZimmunWithAFig

import VerifiedTalmud.Catalog
/-! 67a:2–3. The flags record dough made after conversion and a case of doubt. A true flag is the tithe of grain smoothed by a gentile, a false one ḥalla of dough he rolled. -/
namespace Talmud.DoughRolledByAGentile
open Catalog

def paragraph2 : List String := ["בעי", "רבא", "גלגול", "עובד", "כוכבים", "מאי", "מיתנא", "תנן", "גר", "שנתגייר", "והיתה", "לו", "עיסה", "נעשה", "עד", "שלא", "נתגייר", "פטור", "משנתגייר", "חייב", "ספק", "חייב"]
def paragraph3 : List String := ["הא", "מאן", "קתני", "לה", "דברי", "הכל", "היא", "ואפילו", "רבי", "מאיר", "ורבי", "יהודה", "דקמחייבי", "התם", "פטרי", "הכא"]

def words : List String := paragraph2 ++ paragraph3
abbrev challaDue (madeAfterConversion doubtful : Bool) := madeAfterConversion || doubtful
abbrev obligate (grainTithe : Bool) := grainTithe

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 9 = ["נעשה", "עד", "שלא", "נתגייר", "פטור", "משנתגייר", "חייב", "ספק", "חייב"]) ∧
    (challaDue a d = false ↔ (a = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 9 = ["ואפילו", "רבי", "מאיר", "ורבי", "יהודה", "דקמחייבי", "התם", "פטרי", "הכא"]) ∧
    (obligate true = true ∧ obligate false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoughRolledByAGentile

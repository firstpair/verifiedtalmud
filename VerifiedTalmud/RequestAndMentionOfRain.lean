import VerifiedTalmud.Catalog
/-! 4b:4–5. The flags mark that the baraita speaks of the request for rain and that the mishna speaks of its mention. If rain is mentioned when it is not yet requested, it should be mentioned when it is requested. Requesting without mentioning, which Rav Ḥisda’s answer entails, fails the test. -/
namespace Talmud.RequestAndMentionOfRain
open Catalog

def paragraph4 : List String := ["אמר", "רב", "חסדא", "לא", "קשיא", "כאן", "לשאול", "כאן", "להזכיר", "מישאל", "שאיל", "ואזיל", "להזכיר", "ביו\"ט", "הראשון", "פסיק"]
def paragraph5 : List String := ["אמר", "עולא", "הא", "דרב", "חסדא", "קשיא", "(משלי", "י,", "כו)", "כחומץ", "לשינים", "וכעשן", "לעינים", "ומה", "במקום", "שאינו", "שואל", "מזכיר", "במקום", "ששואל", "אינו", "דין", "שיהא", "מזכיר"]

def words : List String := paragraph4 ++ paragraph5
abbrev reconciled (baraitaOfRequest mishnaOfMention : Bool) := baraitaOfRequest && mishnaOfMention
abbrev coherent (requests mentions : Bool) := !requests || mentions

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 5 = ["אמר", "רב", "חסדא", "לא", "קשיא"]) else
  if p = «ulla» then decide ((words.drop 16).take 3 = ["אמר", "עולא", "הא"]) else
  false

theorem textualCase (b m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 5).take 4 = ["כאן", "לשאול", "כאן", "להזכיר"]) ∧
    (reconciled b m = true ↔ (b = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem consequence (r m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 34).take 6 = ["במקום", "ששואל", "אינו", "דין", "שיהא", "מזכיר"]) ∧
    (coherent r m = false ↔ (r = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.RequestAndMentionOfRain

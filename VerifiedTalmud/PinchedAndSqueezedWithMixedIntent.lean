import VerifiedTalmud.Catalog
/-! 65a:1–2. The flags mark that only the intent to eat beyond the time was present and that it concerned an olive-bulk. If a not-for-its-sake intent was also present in either pinching or squeezing, the permitting act was not offered properly, so there is no karet. Half an olive-bulk outside and half an olive-bulk the next day disqualify the offering but carry no karet. -/
namespace Talmud.PinchedAndSqueezedWithMixedIntent
open Catalog

def paragraph1 : List String := ["חטאת", "העוף", "שמלקו", "שלא", "לשמה", "ומיצה", "הדם", "חוץ", "לזמנו", "או", "שמלק", "חוץ", "לזמנו", "ומיצה", "דמו", "שלא", "לשמה", "או", "שמלק", "ומיצה", "הדם", "שלא", "לשמה", "זהו", "שלא", "קרב", "המתיר", "כמצותו"]
def paragraph2 : List String := ["לאכול", "כזית", "בחוץ", "כזית", "למחר", "כזית", "למחר", "כזית", "בחוץ", "כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר", "כחצי", "זית", "למחר", "כחצי", "זית", "בחוץ", "פסול", "ואין", "בו", "כרת"]

def words : List String := paragraph1 ++ paragraph2
abbrev karet (sameIntentOnly olivesBulk : Bool) : Bool := sameIntentOnly && olivesBulk

theorem textualCase (b : Bool) :
    ((words.drop 23).take 5 = ["זהו", "שלא", "קרב", "המתיר", "כמצותו"]) ∧
    (karet false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    ((words.drop 37).take 6 = ["כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר"]) ∧
    (karet s false = false ∧ karet true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PinchedAndSqueezedWithMixedIntent

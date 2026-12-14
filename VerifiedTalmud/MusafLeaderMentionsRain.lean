import VerifiedTalmud.Catalog
/-! 4b:1–2. The flags mark that request and mention of rain are separate matters and that the mishna speaks of the request. On both, the mishna agrees with Rabbi Eliezer as well as with Rabbi Yehoshua. Rabbi Eliezer is Rabbi Eliezer ben Hyrcanus; Rabbi Yehoshua is Rabbi Yehoshua ben Ḥananya. The flags mark the additional (musaf) leader and the first day of the season (the Eighth Day of Assembly). On the first day the musaf leader mentions it and the morning leader does not; on the last day (Passover) it is the reverse. -/
namespace Talmud.MusafLeaderMentionsRain
open Catalog

def paragraph1 : List String := ["רבי", "יהושע", "היא", "דאמר", "משעת", "הנחתו", "אמר", "רבא", "אפילו", "תימא", "רבי", "אליעזר", "שאלה", "לחוד", "והזכרה", "לחוד:"]
def paragraph2 : List String := ["רבי", "יהודה", "אומר", "העובר", "לפני", "התיבה", "כו':"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitsEliezer (separate aboutRequest : Bool) : Bool := separate && aboutRequest
abbrev mentionsRain (musaf firstDay : Bool) : Bool := if firstDay then musaf else !musaf

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 3 = ["רבי", "יהושע", "היא"]) else
  if p = «rava» then decide ((words.drop 6).take 3 = ["אמר", "רבא", "אפילו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 3 = ["רבי", "אליעזר", "שאלה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["אליעזר", "שאלה", "לחוד", "והזכרה"]) ∧
    (fitsEliezer s r = true ↔ s = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 6 = ["רבי", "יהודה", "אומר", "העובר", "לפני", "התיבה"]) ∧
    (mentionsRain m f = true ↔ (m = true ∧ f = true) ∨ (m = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.MusafLeaderMentionsRain

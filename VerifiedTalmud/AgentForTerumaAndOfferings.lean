import VerifiedTalmud.Catalog
/-! 41b:1–4. From “you also”. The flag says whether the source can be refuted. No, for they apply to non-sacred matters. -/
namespace Talmud.AgentForTerumaAndOfferings
open Catalog

def paragraph1 : List String := ["פיחת", "עשרה", "או", "הוסיף", "עשרה", "תרומתו", "תרומה", "מנלן", "וכי", "תימא", "דיליף", "מגירושין", "מה", "לגירושין", "שכן", "ישנן", "חול", "אמר", "קרא", "אתם", "(במדבר", "יח,", "כח)", "גם", "אתם", "לרבות", "את", "השליח"]
def paragraph2 : List String := ["ונכתוב", "רחמנא", "בתרומה", "וניתו", "הנך", "ונגמרו", "מיניה", "משום", "דאיכא", "למפרך", "שכן", "ישנה", "במחשבה"]
def paragraph3 : List String := ["והא", "דתנן", "חבורה", "שאבד", "פסחה", "ואמרו", "לאחד", "צא", "ובקש", "ושחוט", "עלינו", "והלך", "ומצא", "ושחט", "והן", "לקחו", "ושחטו", "אם", "שלו", "נשחט", "ראשון", "הוא", "אוכל", "משלו", "והם", "אוכלים", "ושותים", "עמו"]
def paragraph4 : List String := ["מנלן", "וכי", "תימא", "דיליף", "מהנך", "מה", "להנך", "שכן", "ישנן", "חול", "אצל", "קדשים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev derivable2321 (refuted : Bool) := !refuted

theorem textualCase  :
    ((words.drop 23).take 5 = ["גם", "אתם", "לרבות", "את", "השליח"]) ∧
    (derivable2321 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 74).take 7 = ["מה", "להנך", "שכן", "ישנן", "חול", "אצל", "קדשים"]) ∧
    (derivable2321 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentForTerumaAndOfferings

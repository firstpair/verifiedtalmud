import VerifiedTalmud.Catalog
/-! 33a:6–7. The flag says whether tied. Permitted. -/
namespace Talmud.TiedTogetherForbidden
open Catalog

def paragraph6 : List String := ["והבאין", "מותרין:", "ארשב\"ל", "לא", "שנו", "אלא", "שאין", "קשורין", "זה", "בזה", "אבל", "קשורין", "זה", "בזה", "אסורין", "אימא", "דעתו", "לחזור:"]
def paragraph7 : List String := ["נודות", "העובדי", "כוכבים", "וקנקניהם:", "ת\"ר", "נודות", "העובדי", "כוכבים", "גרודים", "חדשים", "מותרין", "ישנים", "ומזופפין", "אסורין", "עובד", "כוכבים", "ריבבן", "ועיבדן", "ונתן", "לתוכן", "יין", "וישראל", "עומד", "על", "גביו", "אינו", "חושש"]

def words : List String := paragraph6 ++ paragraph7
abbrev permitted4818 (tied : Bool) : Bool := !tied

theorem textualCase  :
    ((words.drop 3).take 7 = ["לא", "שנו", "אלא", "שאין", "קשורין", "זה", "בזה"]) ∧
    (permitted4818 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["נודות", "העובדי", "כוכבים", "גרודים", "חדשים", "מותרין"]) ∧
    (permitted4818 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TiedTogetherForbidden

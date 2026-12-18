import VerifiedTalmud.Catalog
/-! 30b:11. His idolatrous relatives. One sold to serve idolatry itself. -/
namespace Talmud.OffshootOfAStrangersFamily
open Catalog

def words : List String := ["משפחת", "גר", "זה", "העובד", "כוכבים", "כשהוא", "אומר", "או", "לעקר", "(משפחת", "גר)", "זה", "הנמכר", "ונעשה", "משרת", "לעבודת", "כוכבים", "עצמה"]

abbrev meanings2656 : List String := ["idolater relatives","servant of idolatry"]

theorem textualCase  :
    ((words.drop 0).take 5 = ["משפחת", "גר", "זה", "העובד", "כוכבים"]) ∧
    (meanings2656.head? = some "idolater relatives") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["זה", "הנמכר", "ונעשה", "משרת", "לעבודת", "כוכבים", "עצמה"]) ∧
    (meanings2656.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffshootOfAStrangersFamily

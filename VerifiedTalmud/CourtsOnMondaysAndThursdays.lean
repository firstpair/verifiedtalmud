import VerifiedTalmud.Catalog
/-! 82a:8–9. Days are numbered from Sunday as 1. Courts sit on the second and fifth days, Monday and Thursday, when villagers come to town for the Torah reading, and on no other day. Laundry is done on the fifth day, Thursday, in honor of Shabbat, two days before the seventh; it falls on a court day. -/
namespace Talmud.CourtsOnMondaysAndThursdays
open Catalog

def paragraph8 : List String := ["ודנין", "בשני", "ובחמישי", "דשכיחי", "דאתו", "למקרא", "בסיפרא:"]
def paragraph9 : List String := ["ושיהו", "מכבסין", "בחמישי", "בשבת", "משום", "כבוד", "שבת:"]

def words : List String := paragraph8 ++ paragraph9
abbrev courtDay (d : Nat) : Bool := d == 2 || d == 5
abbrev laundryDay (d : Nat) : Bool := d == 5

theorem textualCase  :
    ((words.drop 0).take 3 = ["ודנין", "בשני", "ובחמישי"]) ∧
    (courtDay 2 = true ∧ courtDay 5 = true ∧ courtDay 3 = false ∧ courtDay 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["ושיהו", "מכבסין", "בחמישי", "בשבת"]) ∧
    (laundryDay 5 = true ∧ laundryDay 6 = false ∧ courtDay 5 = laundryDay 5 ∧ 7 - 5 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtsOnMondaysAndThursdays

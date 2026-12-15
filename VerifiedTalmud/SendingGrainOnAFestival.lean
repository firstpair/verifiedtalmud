import VerifiedTalmud.Catalog
/-! 14b:9. View 0 is Beit Hillel, who allow animals, wine, oil, flour and legumes but not grain; the flag marks grain. View 1 is Rabbi Shimon, who permits sending grain as well. Rabbi Shimon of the Mishnah is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.SendingGrainOnAFestival
open Catalog

def words : List String := ["מתני׳", "בית", "שמאי", "אומרים", "אין", "משלחין", "ביום", "טוב", "אלא", "מנות", "ובית", "הלל", "אומרים", "משלחין", "בהמה", "חיה", "ועוף", "בין", "חיין", "בין", "שחוטין", "משלחין", "יינות", "שמנים", "וסלתות", "וקטניות", "אבל", "לא", "תבואה", "ורבי", "שמעון", "מתיר", "בתבואה:"]

abbrev maySend (view : Nat) (grain : Bool) : Bool := !grain || decide (view = 1)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 3 = ["ורבי", "שמעון", "מתיר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 8 = ["משלחין", "יינות", "שמנים", "וסלתות", "וקטניות", "אבל", "לא", "תבואה"]) ∧
    (maySend 0 g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 3 = ["ורבי", "שמעון", "מתיר"]) ∧
    (maySend 1 g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SendingGrainOnAFestival

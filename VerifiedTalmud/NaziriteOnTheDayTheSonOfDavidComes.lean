import VerifiedTalmud.Catalog
/-! 43a:19. On Shabbat and Festivals, since the son of David will not come on those days; the flags mark Shabbat or a Festival and an ordinary weekday. To be a nazirite on the day the son of David comes; the model marks drinking forbidden on weekdays, when the vow may take effect. -/
namespace Talmud.NaziriteOnTheDayTheSonOfDavidComes
open Catalog

def words : List String := ["תא", "שמע", "הריני", "נזיר", "ביום", "שבן", "דוד", "בא", "מותר", "לשתות", "יין", "בשבתות", "ובימים", "טובים"]

abbrev mayDrink (shabbatOrFestival : Bool) (weekday : Bool) : Bool := shabbatOrFestival && !weekday

theorem textualCase (w : Bool) :
    ((words.drop 8).take 6 = ["מותר", "לשתות", "יין", "בשבתות", "ובימים", "טובים"]) ∧
    (mayDrink true false = true ∧ mayDrink false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    ((words.drop 2).take 6 = ["הריני", "נזיר", "ביום", "שבן", "דוד", "בא"]) ∧
    (mayDrink s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NaziriteOnTheDayTheSonOfDavidComes

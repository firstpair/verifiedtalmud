import VerifiedTalmud.Catalog
/-! 53b:18. The flags mark that the object is an altar (not a platform) and that most of it has been destroyed. The baraita, supporting Rabbi Yoḥanan and Reish Lakish, permits a damaged platform but forbids an altar until most is destroyed. A platform is a single stone; an altar is many stones, so one stone with at least one more gives at least two. -/
namespace Talmud.DamagedPlatformAndAltar
open Catalog

def words : List String := ["תניא", "כוותיה", "דר'", "יוחנן", "ור\"ל", "בימוס", "שנפגם", "מותר", "מזבח", "שנפגם", "אסור", "עד", "שינתץ", "רובו", "ה\"ד", "בימוס", "ה\"ד", "מזבח", "א\"ר", "יעקב", "בר", "אידי", "אמר", "ר'", "יוחנן", "בימוס", "אבן", "אחת", "מזבח", "אבנים", "הרבה"]

abbrev stillForbidden (isAltar mostDestroyed : Bool) : Bool := isAltar && !mostDestroyed
abbrev altarStones (platform added : Nat) : Nat := platform + added

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 1 = ["ור\"ל"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 19).take 3 = ["יעקב", "בר", "אידי"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 8).take 6 = ["מזבח", "שנפגם", "אסור", "עד", "שינתץ", "רובו"]) ∧
    (stillForbidden a m = true ↔ a = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (p a : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 25).take 6 = ["בימוס", "אבן", "אחת", "מזבח", "אבנים", "הרבה"]) ∧
    (p = 1 → a ≥ 1 → altarStones p a ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold altarStones
  omega

end Talmud.DamagedPlatformAndAltar

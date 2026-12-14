import VerifiedTalmud.Catalog
/-! 34b:15–17. Rav and Shmuel set the Mishnah by Rabbi Meir’s rule. The flags mark bricks laid loose without mortar and a Festival day. Limit 1 is loosely stacked bricks, reported in Shmuel’s name. Limit 2 is a Festival and not the Sabbath. -/
namespace Talmud.BrickCupboardOnFestival
open Catalog

def paragraph15 : List String := ["רב", "ושמואל", "דאמרי", "תרוייהו", "הכא", "במגדל", "של", "לבנים", "עסקינן", "ור\"מ", "היא", "דאמר", "פוחת", "לכתחילה", "ונוטל", "דתנן", "בית", "שמילאהו", "פירות", "סתום", "ונפחת", "נוטל", "ממקום", "הפחת", "ר'", "מאיר", "אומר", "פוחת", "ונוטל", "לכתחילה"]
def paragraph16 : List String := ["והאמר", "רב", "נחמן", "בר", "אדא", "אמר", "שמואל", "באוירא", "דליבני", "הכא", "נמי", "באוירא", "דליבני"]
def paragraph17 : List String := ["והא", "אמר", "רבי", "זירא", "בי\"ט", "אמרו", "אבל", "לא", "בשבת", "ה\"נ", "בי\"ט"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev mayBreach (looseBricks festival : Bool) := looseBricks && festival
abbrev limit (p : Person) : Nat := if p = «rav-nahman-b-adda» then 1 else if p = «rav-zera» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["ושמואל", "דאמרי"]) else
  if p = «rabbi-meir» then decide ((words.drop 25).take 3 = ["מאיר", "אומר", "פוחת"]) else
  if p = «rav-nahman-b-adda» then decide ((words.drop 32).take 3 = ["נחמן", "בר", "אדא"]) else
  if p = «rav-zera» then decide ((words.drop 45).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (l f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-nahman-b-adda» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 27).take 3 = ["פוחת", "ונוטל", "לכתחילה"]) ∧
    (mayBreach l f = true ↔ l = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-nahman-b-adda» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 49).take 3 = ["אבל", "לא", "בשבת"]) ∧
    (limit «rav-nahman-b-adda» = 1 ∧ limit «rav-zera» = 2 ∧ limit «rav-nahman-b-adda» ≠ limit «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrickCupboardOnFestival

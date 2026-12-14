import VerifiedTalmud.Catalog
/-! 47a:8–10. The eighth day has one bull. The plural used for the other days means at least two. Rav Naḥman bar Yitzḥak points to the conjunction “and on the day,” Rav Ashi to the plural “their regulation.” The eighth day has neither. -/
namespace Talmud.EighthDayWordingDiffers
open Catalog

def paragraph8 : List String := ["(אמר", "רב", "פפא)", "הכא", "כתיב", "פר", "התם", "כתיב", "פרים"]
def paragraph9 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "הכא", "כתיב", "ביום", "התם", "כתיב", "וביום"]
def paragraph10 : List String := ["רב", "אשי", "אמר", "הכא", "כתיב", "(במדבר", "כט,", "ו)", "כמשפט", "התם", "כתיב", "כמשפטם"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev joined (conjunction pluralForm : Bool) := conjunction || pluralForm

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא)"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 9).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (e s : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 6 = ["הכא", "כתיב", "פר", "התם", "כתיב", "פרים"]) ∧
    (e = 1 → 2 ≤ s → e < s ∧ 1 ≤ s - e) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 6 = ["הכא", "כתיב", "ביום", "התם", "כתיב", "וביום"] ∧
     (words.drop 3).take 2 = ["הכא", "כתיב"] ∧
     (words.drop 28).take 4 = ["כמשפט", "התם", "כתיב", "כמשפטם"]) ∧
    (joined c p = false ↔ c = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.EighthDayWordingDiffers

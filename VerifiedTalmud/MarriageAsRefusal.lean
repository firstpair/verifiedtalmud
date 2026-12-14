import VerifiedTalmud.Catalog
/-! 108a:4. The flags mark an explicit declaration of refusal and a later marriage to another man. The teaching reported in the name of Rabbi Yehuda ben Beteira treats her marriage as her refusal. He is not modeled because the catalog has two sages of that name. -/
namespace Talmud.MarriageAsRefusal
open Catalog

def words : List String := ["רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "כל", "תינוקת", "וכו':", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "חנינא", "בן", "אנטיגנוס", "תנא", "קטנה", "שלא", "מיאנה", "ועמדה", "ונשאת", "משום", "רבי", "יהודה", "בן", "בתירה", "אמרו", "נישואיה", "הן", "הן", "מיאוניה"]

abbrev refused (declared remarried : Bool) := declared || remarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 1).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 5 = ["קטנה", "שלא", "מיאנה", "ועמדה", "ונשאת"]) ∧
    (refused d m = false ↔ d = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 4 = ["נישואיה", "הן", "הן", "מיאוניה"]) ∧
    (refused false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MarriageAsRefusal

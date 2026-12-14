import VerifiedTalmud.Catalog
/-! 59b:10–11. Twenty-four went out across Neharde’a after Levi’s ruling; eighteen from one alley in Meḥoza after Rabba bar Avuh’s. Levi is taken to be Levi ben Sisi, as the Babylonian Talmud names him without patronymic. The first flag marks an item of clothing and the second gilding. Rav Safra compares the belt to a gilded cloak, so gilding does not change the ruling. The Rav Shmuel cited by Rav Yehuda is not linked. -/
namespace Talmud.GoldenBeltsAndKelila
open Catalog

def paragraph10 : List String := ["דרש", "לוי", "בנהרדעא", "כלילא", "שרי", "נפיק", "עשרין", "וארבע", "כלילי", "מכולה", "נהרדעא", "דרש", "רבה", "בר", "אבוה", "במחוזא", "כלילא", "שרי", "ונפקו", "תמני", "סרי", "כלילי", "מחדא", "מבואה"]
def paragraph11 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "שמואל", "קמרא", "שרי", "איכא", "דאמרי", "דארוקתא", "ואמר", "רב", "ספרא", "מידי", "דהוה", "אטלית", "מוזהבת"]

def words : List String := paragraph10 ++ paragraph11
abbrev total (first second : Nat) : Nat := first + second
abbrev permitted (clothing gilded : Bool) := if gilded then clothing else clothing

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 3 = ["דרש", "לוי", "בנהרדעא"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 11).take 4 = ["דרש", "רבה", "בר", "אבוה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav-safra» then decide ((words.drop 35).take 3 = ["ואמר", "רב", "ספרא"]) else
  false

theorem textualCase (n m : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 5).take 4 = ["נפיק", "עשרין", "וארבע", "כלילי"] ∧
     (words.drop 18).take 4 = ["ונפקו", "תמני", "סרי", "כלילי"]) ∧
    (n = 24 → m = 18 → total n m = 42) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (c g : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 38).take 4 = ["מידי", "דהוה", "אטלית", "מוזהבת"]) ∧
    (permitted c true = permitted c false ∧ permitted true g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

end Talmud.GoldenBeltsAndKelila

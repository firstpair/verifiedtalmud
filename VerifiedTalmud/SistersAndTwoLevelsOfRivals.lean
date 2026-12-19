import VerifiedTalmud.Catalog
/-! 28b:17–20. Use Rav Safra’s example on Rabbi Shimon’s view. In the given birth order each widow is barred to the brother born just after her first husband’s death. Toggle either the brother or the widow and the status reverses. The personal names here label roles in the hypothetical family. Measure the depth of co-wife relationships from each sister. The intermediate brothers’ other wives provide one level. Repeating the arrangement with Gad and Asher provides the next. Count only a complete chain. -/
namespace Talmud.SistersAndTwoLevelsOfRivals
open Catalog

def paragraph17 : List String := ["האסורה", "לזה", "מותרת", "לזה", "והאסורה", "לזה", "מותרת", "לזה", "ואחותה", "שהיא", "יבמתה"]
def paragraph18 : List String := ["ל\"ל", "ייבם", "יהודה", "בלא", "ייבם", "יהודה", "נמי", "משכחת", "לה"]
def paragraph19 : List String := ["משום", "צרה", "הא", "תינח", "צרה", "צרה", "דצרה", "מאי", "איכא", "למימר"]
def paragraph20 : List String := ["כגון", "דהדר", "ויבמינהו", "נמי", "גד", "ואשר:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
def context28bp15 : List String := ["ורב", "ספרא", "מתרגם", "אף", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ומשכחת", "לה", "בשיתא", "אחי", "ואליבא", "דר\"ש", "וסימניך", "מת", "נולד", "וייבם", "מת", "נולד", "וייבם"]
def context28bp16 : List String := ["ראובן", "ושמעון", "נשואין", "שתי", "אחיות", "לוי", "ויהודה", "נשואין", "שתי", "נכריות", "מת", "ראובן", "נולד", "יששכר", "וייבם", "לוי", "מת", "שמעון", "נולד", "זבולן", "וייבם", "יהודה", "מתו", "לוי", "ויהודה", "בלא", "בנים", "ונפלו", "להו", "קמי", "יששכר", "וזבולן"]
def excluded (firstWidow firstBrother : Bool) := firstWidow == firstBrother
def depth (middle further : Bool) :=
  if middle then if further then 2 else 1 else 0
def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((context28bp15.drop 0).take 2 = ["ורב", "ספרא"]) else
  if p = «shimon-bar-yochai» then decide ((context28bp15.drop 14).take 1 = ["דר\"ש"]) else
  false

theorem textualCase (w b : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["האסורה", "לזה", "מותרת", "לזה"] ∧
     (words.drop 14).take 6 = ["בלא", "ייבם", "יהודה", "נמי", "משכחת", "לה"]) ∧
    (((context28bp16.drop 10).take 12 = ["מת", "ראובן", "נולד", "יששכר", "וייבם", "לוי", "מת", "שמעון", "נולד", "זבולן", "וייבם", "יהודה"]) ∧ (excluded w b ≠ excluded w (!b) ∧ excluded w b = excluded (!w) (!b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 2 = ["משום", "צרה"] ∧
     (words.drop 25).take 2 = ["צרה", "דצרה"] ∧
     (words.drop 34).take 2 = ["גד", "ואשר:"]) ∧
    ((depth m f = 2 ↔ m = true ∧ f = true) ∧ (depth m false = 1 ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.SistersAndTwoLevelsOfRivals

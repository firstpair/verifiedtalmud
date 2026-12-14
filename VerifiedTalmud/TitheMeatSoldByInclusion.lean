import VerifiedTalmud.Catalog
/-! 31b:13–16. The first flag marks orphans’ tithe, the second an artifice that is evident. For orphans the inclusion is allowed. With the etrog the matter is not evident; with the meat it is. -/
namespace Talmud.TitheMeatSoldByInclusion
open Catalog

def paragraph13 : List String := ["מאי", "קאמר", "אמר", "אביי", "הכי", "קאמר", "מעשר", "בהמה", "של", "יתומים", "מוכרין", "אותו", "בהבלעה"]
def paragraph14 : List String := ["מכלל", "דגדול", "בהבלעה", "לא", "מאי", "שנא", "מהא", "דתניא", "הלוקח", "לולב", "מחבירו", "בשביעית", "נותן", "לו", "אתרוג", "במתנה", "לפי", "שאינו", "רשאי", "ללוקחו", "בשביעית"]
def paragraph15 : List String := ["והוינן", "בה", "לא", "רצה", "ליתן", "לו", "במתנה", "מאי", "ואמר", "רב", "הונא", "מבליע", "לו", "דמי", "אתרוג", "בלולב"]
def paragraph16 : List String := ["התם", "לא", "מוכחא", "מילתא", "הכא", "מוכחא", "מילתא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev inclusionAllowed (ofOrphans evident : Bool) := ofOrphans || !evident

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 4 = ["אמר", "אביי", "הכי", "קאמר"]) else
  if p = «rav-huna» then decide ((words.drop 42).take 4 = ["ואמר", "רב", "הונא", "מבליע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 6).take 7 = ["מעשר", "בהמה", "של", "יתומים", "מוכרין", "אותו", "בהבלעה"]) ∧
    (inclusionAllowed true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 50).take 7 = ["התם", "לא", "מוכחא", "מילתא", "הכא", "מוכחא", "מילתא"]) ∧
    (inclusionAllowed false false = true ∧ inclusionAllowed false true = false ∧ inclusionAllowed o false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TitheMeatSoldByInclusion

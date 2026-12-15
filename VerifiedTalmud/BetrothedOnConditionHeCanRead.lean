import VerifiedTalmud.Catalog
/-! 49a:11–12. Three verses (Rabbi Yehuda, the Tanna rabbi-yehudah-b-ilai, also requires translating them). First flag: he said “literate” (three verses suffice); second: he reads Torah, Prophets and Writings precisely. Having said “reader”, he must do the latter. -/
namespace Talmud.BetrothedOnConditionHeCanRead
open Catalog

def paragraph11 : List String := ["תנו", "רבנן", "על", "מנת", "שאני", "קריינא", "כיון", "שקרא", "שלשה", "פסוקים", "בבית", "הכנסת", "הרי", "זו", "מקודשת", "ר'", "יהודה", "אומר", "עד", "שיקרא", "ויתרגם", "יתרגם", "מדעתיה", "והתניא", "ר'", "יהודה", "אומר", "המתרגם", "פסוק", "כצורתו", "הרי", "זה", "בדאי", "והמוסיף", "עליו", "הרי", "זה", "מחרף", "ומגדף", "אלא", "מאי", "תרגום", "תרגום", "דידן"]
def paragraph12 : List String := ["והני", "מילי", "דא\"ל", "קריינ'", "אבל", "אמר", "לה", "קרא", "אנא", "עד", "דקרי", "אורייתא", "נביאי", "וכתובי", "בדיוקא"]

def words : List String := paragraph11 ++ paragraph12
abbrev versesNeeded : Nat := 3
abbrev betrothed (saidLiterate readsAllScripture : Bool) : Bool := saidLiterate || readsAllScripture

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 1 = ["יהודה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["כיון", "שקרא", "שלשה", "פסוקים", "בבית", "הכנסת"]) ∧
    (versesNeeded = 3 ∧ (k < versesNeeded → k ≤ 2)) := by
  refine ⟨by decide, ?_⟩
  unfold versesNeeded
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 53).take 6 = ["עד", "דקרי", "אורייתא", "נביאי", "וכתובי", "בדיוקא"]) ∧
    (betrothed true r = true ∧ betrothed false true = true ∧ betrothed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BetrothedOnConditionHeCanRead

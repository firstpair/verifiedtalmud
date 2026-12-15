import VerifiedTalmud.Catalog
/-! 44b:1–2. The first flag marks a union forbidden on pain of karet, the second Shimon HaTimni’s view. For him such a child is no mamzer, though he is still of flawed lineage. The first flag marks a prohibition that applies to everyone, the second the rule for a widow married to a High Priest. If the widow’s child is flawed though her prohibition is not universal, a child of a universal prohibition is flawed all the more. -/
namespace Talmud.ShimonHaTimniAndTheWidowAFortiori
open Catalog

def paragraph1 : List String := ["שהולד", "פגום", "לכהונה", "מאן", "הכל", "מודים", "שמעון", "התימני", "דאע\"ג", "דאמר", "שמעון", "התימני", "אין", "ממזר", "מחייבי", "לאוין", "נהי", "דממזר", "לא", "הוי", "פגום", "מיהא", "הוי"]
def paragraph2 : List String := ["מק\"ו", "מאלמנה", "ומה", "אלמנה", "לכ\"ג", "שאין", "איסורה", "שוה", "בכל", "בנה", "פגום", "זו", "שאיסורה", "שוה", "בכל", "אינו", "דין", "שבנה", "פגום"]

def words : List String := paragraph1 ++ paragraph2
abbrev isMamzer (fromKaret timniView : Bool) : Bool := fromKaret || !timniView
abbrev childFlawed (universal widowRule : Bool) : Bool := universal || widowRule

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatimni» then decide ((words.drop 6).take 2 = ["שמעון", "התימני"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shimon-hatimni» = true ∧
     (words.drop 12).take 4 = ["אין", "ממזר", "מחייבי", "לאוין"]) ∧
    (isMamzer false true = false ∧ isMamzer true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-hatimni» = true ∧
     (words.drop 34).take 8 = ["זו", "שאיסורה", "שוה", "בכל", "אינו", "דין", "שבנה", "פגום"]) ∧
    (childFlawed true w = true ∧ childFlawed false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ShimonHaTimniAndTheWidowAFortiori
